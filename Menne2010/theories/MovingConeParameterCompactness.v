(** Menne (2010), proof of 3.2, pp. 379–380.
    Take one convergent subsequence of the normalised offsets,
    radii and centres, and preserve the original parameter
    bounds and the positive lower bound for the limiting radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom FiniteCoordinates DualMapHaarMeasure MetricProductBackground MetricPairDistance TopologicalProductMaps
  MetricClosedBalls RealMetricBackground EuclideanClosedBallCompact
  FlatCompactnessFilters.
From Allard Require Import AllardGrassmann.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** The set where one continuous real function is below another is closed. *)
Local Lemma closed_le_continuous (R : realType) (T : topologicalType) (f g : T -> R^o) :
  continuous f -> continuous g -> closed [set p | f p <= g p].
Proof.
move=> hf hg.
have -> : [set p | f p <= g p] = (fun p => g p - f p) @^-1` [set x : R^o | 0 <= x].
  by apply/seteqP; split=> p /=; rewrite subr_ge0.
apply: preimage_closed; last exact: closed_ge.
by move=> p _; exact: (@continuousB R R^o T g f p (hg p) (hf p)).
Qed.

Section MovingConeParameterCompactness.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation S := (real_line_metric R).
Variable T : projection_grassmann R n k.
Local Notation proj := (set_val T : Hom E E).
Variables (M : R) (d t : nat -> R) (z : nat -> X).
Local Notation cb b := (@metric_closed_ball R X 0 b).
Local Notation Q := (@metric_product R (@metric_product R S S) X).

Theorem menne_moving_cone_parameter_compactness :
  (forall i, [ /\ 0 <= d i, 0 < t i, Num.max (d i) 1 <= M*t i, d i+t i <= 1 &
      cb (d i) (z i) /\ proj (z i) = z i ]) ->
  exists (j : nat -> nat) (d0 t0 : R) (z0 : X),
    [ /\ (forall i, (j i < j i.+1)%N),
      (fun i => (d (j i) : R^o)) @ \oo --> d0,
      (fun i => (t (j i) : R^o)) @ \oo --> t0,
      (fun i => z (j i)) @ \oo --> z0 &
      [ /\ 0 <= d0, 0 < t0, Num.max d0 1 <= M*t0, d0+t0 <= 1 & cb d0 z0 /\ proj z0 = z0 ] ].
Proof.
move=> bounds.
pose u i : Q := ((d i,t i),z i).
pose du (w : Q) : R^o := w.1.1.
pose tu (w : Q) : R^o := w.1.2.
pose zu (w : Q) : X := w.2.
pose K : set Q := (`[0,1] `*` `[0,1]) `*` cb 1.
pose D1 : set Q := [set w | 1 <= M*tu w].
pose D2 : set Q := [set w | du w <= M*tu w].
pose D3 : set Q := [set w | du w+tu w <= 1].
pose D4 : set Q := [set w | cb (du w) (zu w)].
pose D5 : set Q := [set w | proj (zu w) = zu w].
pose D := D1 `&` (D2 `&` (D3 `&` (D4 `&` (D5 `&` K)))).
have cd : continuous du.
  move=> w; exact: continuous_comp (@first_projection_continuous _ _ w) (@first_projection_continuous _ _ w.1).
have ct : continuous tu.
  move=> w; exact: continuous_comp (@first_projection_continuous _ _ w) (@second_projection_continuous _ _ w.1).
have cz : continuous zu := @second_projection_continuous _ _.
have cMt : continuous (fun w : Q => (M*tu w : R^o)).
  by move=> w; apply: cvgM; [exact: cvg_cst | exact: ct].
have csum : continuous (fun w : Q => (du w+tu w : R^o)).
  by move=> w; apply: cvgD; [exact: cd | exact: ct].
have cdist : continuous (fun w : Q => (mdist (0 : X) (zu w) : R^o)).
  pose pair (w : Q) : (X * X)%type := (0,zu w).
  have pair_continuous : continuous pair :=
    topological_pair_continuous (@cst_continuous Q X (0 : X)) cz.
  move=> w.
  exact: (@continuous_comp Q [the topologicalType of (X * X)%type] S
    pair (fun p => mdist p.1 p.2) w (@pair_continuous w) (@metric_pair_distance_continuous R X (pair w))).
have cp : continuous (proj : X -> X) :=
  finite_linear_continuous P P (@coordinate_basisP R n) (hom_as_linear proj).
have cpz : continuous (fun w : Q => (proj (zu w) : X)).
  by move=> w; exact: continuous_comp (@cz w) (@cp (zu w)).
have cplane : continuous (fun w : Q => (mdist (proj (zu w) : X) (zu w) : R^o)).
  pose pair (w : Q) : (X * X)%type := (proj (zu w),zu w).
  have pair_continuous : continuous pair := topological_pair_continuous cpz cz.
  move=> w.
  exact: (@continuous_comp Q [the topologicalType of (X * X)%type] S
    pair (fun p => mdist p.1 p.2) w (@pair_continuous w) (@metric_pair_distance_continuous R X (pair w))).
have closed1 : closed D1 := closed_le_continuous (@cst_continuous Q R^o 1) cMt.
have closed2 : closed D2 := closed_le_continuous cd cMt.
have closed3 : closed D3 := closed_le_continuous csum (@cst_continuous Q R^o 1).
have closed4 : closed D4 := closed_le_continuous cdist cd.
have closed5 : closed D5.
  have E5 : D5 = [set w : Q | mdist (proj (zu w) : X) (zu w) <= 0].
    apply/seteqP; split=> w.
    + move=> equal; change (proj (zu w) = zu w) in equal.
      by rewrite /= equal mdistxx.
    + move=> distance; apply: (@mdist_positivity R X).
      by apply/le_anti/andP; split; [exact distance | exact: mdist_ge0].
  rewrite E5.
  exact: closed_le_continuous cplane (@cst_continuous Q R^o 0).
have compact_segment : @compact S `[0,1] := @segment_compact R 0 1.
have compact_K : compact K := compact_setX (compact_setX compact_segment compact_segment)
  (@euclidean_closed_metric_ball_compact R n 0 1).
have closed_K := compact_closed (@metric_hausdorff R Q) compact_K.
have compact_D : compact D.
  apply: (@subclosed_compact Q D K); [|exact compact_K | by move=> w [_ [_ [_ [_ [_ hw]]]]]].
  exact: closedI closed1 (closedI closed2 (closedI closed3 (closedI closed4 (closedI closed5 closed_K)))).
have in_D i : D (u i).
  have [di ti compare sum [dist plane]] := bounds i.
  have /andP [scaled_d scaled_one] : (d i <= M*t i) && (1 <= M*t i) by rewrite -ge_max.
  have d1 : d i <= 1 by lra.
  have t1 : t i <= 1 by lra.
  split; first exact scaled_one.
  split; first exact scaled_d.
  split; first exact sum.
  split; first exact dist.
  split; first exact plane.
  split.
  - by split; rewrite /mkset in_itv /= ?di ?d1 ?(ltW ti) ?t1.
  - exact: le_trans dist d1.
have [j [w [step in_dw converges]]] := @metric_compact_sequence_member R Q D u compact_D in_D.
have [scaled_one [scaled_d [sum [dist [plane [[hd ht] _]]]]]] := in_dw.
have /andP [d0 d1] : 0 <= du w <= 1 by move: hd; rewrite /mkset in_itv.
have /andP [t0 t1] : 0 <= tu w <= 1 by move: ht; rewrite /mkset in_itv.
have positive_t : 0 < tu w.
  case: (ltP 0 (tu w))=> // nonpositive.
  have zero : tu w = 0 by apply/le_anti/andP; split.
  change (is_true (1 <= M*tu w)) in scaled_one.
  by move: scaled_one; rewrite zero mulr0 ler10.
exists j, (du w), (tu w), (zu w); split; first exact step.
- exact: (@continuous_cvg nat Q R^o \oo _ (fun i => u (j i)) du w (cd w) converges).
- exact: (@continuous_cvg nat Q R^o \oo _ (fun i => u (j i)) tu w (ct w) converges).
- exact: (@continuous_cvg nat Q X \oo _ (fun i => u (j i)) zu w (cz w) converges).
- split; [exact d0 | exact positive_t | | exact sum | by split].
  by rewrite ge_max; apply/andP; split.
Qed.

End MovingConeParameterCompactness.
