(** Allard and Almgren (1976), 3(2)--(3), p. 90. A positive
    multiple of the length of an open straight segment has
    the closed segment as support. On an open spherical cut,
    removing the two endpoints gives a relatively open arc. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology set_interval normedtype normed_module lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  InnerNormalization InnerNormInequalities Bilinear EuclideanLebesgueHaar RealMetricBackground MetricClosedBalls
  UnitNormalMetric HausdorffMeasure HausdorffLengthCompatibility HausdorffLengthMaps HausdorffLengthReal
  LebesgueScalarMeasure LebesgueIntervalCharacteristics IntervalBumpFunctions NormMetricScaleContinuity
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSupport MeasureSupportUP.
From Allard1976 Require Import StraightArcDefinition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StraightArcSupport.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (real_line_metric R).
Local Notation N := (inner_norm IP).
Local Notation H := (@hausdorff_measure R X 1).
Variables (x y : X).
Hypothesis distinct : x != y.
Local Notation D := (@allard_almgren_3_open_segment R n x y).

Lemma allard_almgren_3_straight_arc_closed_segment :
  exists F : set X, closed F /\ D `<=` F /\
    F `\` [set x; y] `<=` D /\ D `<=` ~` [set x; y].
Proof.
have nonzero : (y-x : E) != 0 by rewrite subr_eq0 eq_sym.
pose u := inner_normalize IP (y-x).
pose h := N (y-x).
have h0 : 0 < h by rewrite /h inner_norm_gt0.
have unit_pair : dot u u = (1:R) := inner_normalize_square IP nonzero.
have direction : h*:u=y-x := inner_normalizeK IP nonzero.
pose f (t : Y) := (x+t*:u : X).
have distance s t : mdist (f s) (f t)=mdist s t := normal_line_distance unit_pair x s t.
have continuous_f : continuous f.
  apply: (@metric_fixed_lipschitz_continuous R Y X f 1 ler01).
  by move=> s t; rewrite distance mul1r.
have injective_f : injective f.
  move=> s t equal; have zero : mdist s t=0 by rewrite -distance equal mdistxx.
  by move: zero; rewrite real_line_metric_distanceE=> /eqP; rewrite normr_eq0 subr_eq0=> /eqP.
have f0 : f (0:Y)=x by rewrite /f scale0r addr0.
have fh : f (h:Y)=y by rewrite /f direction addrC subrK.
have param t : f ((t*h):Y) = (x+t*:(y-x):X) by rewrite /f -scalerA direction.
have open_rep : D=f @` (`]0,h[%classic : set Y).
  apply/seteqP; split=> z.
  - move=> [t /andP[t0 t1] <-].
    exists ((t*h):Y); last exact: param t.
    rewrite set_itvoo /=; apply/andP; split; first exact: mulr_gt0 t0 h0.
    by rewrite -[ltRHS](mul1r h) ltr_pM2r.
  move=> [t inside <-].
  have /andP[t0 th] : 0<t<h by move: inside; rewrite set_itvoo /=.
  exists (t/h); last by rewrite -param divfK ?gt_eqF.
  change (is_true (0<t/h<1)).
  apply/andP; split; first exact: divr_gt0 t0 h0.
  by rewrite ltr_pdivrMr // mul1r.
pose F := f @` (`[0,h]%classic : set Y).
exists F; split.
- apply: (compact_closed (@metric_hausdorff R X)).
  exact: (@continuous_compact Y X f (`[0,h]%classic : set Y) (continuous_subspaceT continuous_f) (@segment_compact R 0 h)).
rewrite open_rep; split.
- move=> z [t inside <-].
  have /andP[t0 th] : 0 < t < h by move: inside; rewrite set_itvoo /=.
  exists t=> //; by rewrite set_itvcc /= (ltW t0) (ltW th).
split.
- move=> z [[t inside <-] off].
  have /andP[t0 th] : 0 <= t <= h by move: inside; rewrite set_itvcc /=.
  exists t=> //; rewrite set_itvoo /=.
  apply/andP; split.
  + have nonzero_t : t != (0:Y).
      apply/eqP=> same; apply: off; left.
      by change (f t=x); rewrite same f0.
    by rewrite lt_def nonzero_t t0.
  have high : (h:Y) != t.
    apply/eqP=> same; apply: off; right.
    by change (f t=y); rewrite -same fh.
  by rewrite lt_def high th.
move=> z [t inside <-].
have /andP[t0 th] : 0 < t < h by move: inside; rewrite set_itvoo /=.
move=> [ex|ey].
- have equal : (0:Y)=t := injective_f 0 t (etrans f0 (esym ex)).
  by rewrite -equal ltxx in t0.
have equal : (h:Y)=t := injective_f h t (etrans fh (esym ey)).
by rewrite -equal ltxx in th.
Qed.

Lemma allard_almgren_3_straight_arc_positive_on_open (O : set X) :
  open O -> (D `&` O) !=set0 -> (0 < H (D `&` O))%E.
Proof.
move=> open_O [z [[t /andP[t0 t1] <-] Oz]].
have nonzero : (y-x : E) != 0 by rewrite subr_eq0 eq_sym.
pose u := inner_normalize IP (y-x).
pose h := N (y-x).
have h0 : 0 < h by rewrite /h inner_norm_gt0.
have unit_pair : dot u u = (1:R) := inner_normalize_square IP nonzero.
have direction : h*:u=y-x := inner_normalizeK IP nonzero.
pose f (s : Y) := (x+s*:u : X).
pose q (w : X) := (dot (w-x) u : Y).
have hf s v : mdist (f s) (f v)=mdist s v := normal_line_distance unit_pair x s v.
have hq w v : mdist (q w) (q v)<=mdist w v.
  rewrite /q real_line_metric_distanceE inner_metric_distanceE -(bilBl (inner_bilinear IP))
    opprB addrA subrK.
  have unit_norm : N u = 1 := inner_normalize_norm IP nonzero.
  by move: (inner_cauchy IP (w-v) u); rewrite unit_norm mulr1.
have cancel_f : cancel f q.
  move=> s; rewrite /q /f (addrC x (s*:u)) addrK (bilZl (inner_bilinear IP)) unit_pair.
  change (s*(1:R)=s); exact: mulr1.
have continuous_f : continuous f.
  apply: (@metric_fixed_lipschitz_continuous R Y X f 1 ler01).
  by move=> s v; rewrite hf mul1r.
pose J := f @^-1` O `&` (`]0,h[%classic : set Y).
have open_J : open J.
  apply: openI; first exact: (continuousP f).1 continuous_f O open_O.
  have interval_eq : (`]0,h[%classic : set Y) = [set v : Y | 0 < v] `&` [set v : Y | v < h].
    by apply/seteqP; split=> v; rewrite set_itvoo /=; [move/andP|move=> [v0 vh]; rewrite v0 vh].
  rewrite interval_eq.
  exact: openI (@open_gt R 0) (@open_lt R h).
pose s := (t*h : Y).
have sJ : J s.
  split.
  - by change (O (f s)); rewrite /s /f -scalerA direction.
  rewrite set_itvoo /s /=; apply/andP; split; first exact: mulr_gt0 t0 h0.
  by rewrite -[ltRHS](mul1r h) ltr_pM2r.
have [r r0 small] := (metricType_numDomainType.nbhs_mdistP s J).1 (open_nbhs_nbhs (conj open_J sJ)).
pose I := (`]s-r,s+r[%classic : set Y).
have inside : I `<=` J.
  move=> v vI; apply: small.
  change (is_true (mdist s v < r)).
  rewrite real_line_metric_distanceE ltr_norml.
  move: vI; rewrite /I set_itvoo /= => /andP[left right].
  by apply/andP; split; lra.
have image : f @` I `<=` D `&` O.
  move=> w [v vI <-].
  have [Ofv in_interval] := inside v vI.
  have /andP[v0 vh] : 0 < v < h by move: in_interval; rewrite set_itvoo /=.
  split; last exact Ofv.
  exists (v/h).
  - change (is_true (0<v/h<1)).
    apply/andP; split; first exact: divr_gt0 v0 h0.
    by rewrite ltr_pdivrMr // mul1r.
  by rewrite /f -direction scalerA divfK ?gt_eqF.
have nonexpanding a b : mdist (f a) (f b)<=mdist a b by rewrite hf lexx.
have measure := @hausdorff_length_retracted_isometry R Y X f q nonexpanding hq cancel_f I.
rewrite -hausdorff_measure_one_length hausdorff_length_real_eq_lebesgue in measure.
have ordered : s-r < s+r.
  rewrite ltrD2l.
  have negative : -r < 0 by rewrite oppr_lt0.
  exact: lt_trans negative r0.
have scalar := @lebesgue_open_interval_length R (s-r) (s+r) (ltW ordered).
apply: lt_le_trans _ (measure_mono (@hausdorff_measure_is_measure R X 1) image).
by rewrite measure scalar lte_fin subr_gt0.
Qed.

Theorem allard_almgren_3_straight_arc_relative_support (mu : set X -> \bar R) (O : set X) (c : R) :
  open O -> is_measure mu -> 0<c ->
  (forall A, A `<=` O -> mu A = (c%:E * H (D `&` A))%E) ->
  D `&` O = measure_support mu `&` (O `\` [set x; y]).
Proof.
move=> open_O measure_mu c0 mass.
have [F [closed_F [arc_F [interior_F off_ends]]]] := allard_almgren_3_straight_arc_closed_segment.
apply/seteqP; split=> z.
- move=> [Dz Oz]; split; last exact: (conj Oz (off_ends z Dz)).
  apply: (measure_support_neighborhood_law (measure_support_specification mu) z).2=> Q open_Q Qz null.
  have full : (0 < H (D `&` (O `&` Q)))%E.
    exact: (allard_almgren_3_straight_arc_positive_on_open (openI open_O open_Q) (ex_intro _ z (conj Dz (conj Oz Qz)))).
  have null_local : mu (O `&` Q)=0%E.
    exact (@measure_null_subset R X mu measure_mu (O `&` Q) Q (fun _ hz => hz.2) null).
  rewrite (@mass (O `&` Q) (fun _ hz => hz.1)) in null_local.
  have cE : (0 < c%:E)%E by rewrite lte_fin.
  have pos := mule_gt0 cE full.
  by rewrite null_local ltxx in pos.
move=> [supported [Oz off]].
split; last exact Oz.
apply: interior_F; split; last exact off.
apply: contrapT=> outside.
apply: ((measure_support_neighborhood_law (measure_support_specification mu) z).1 supported
  (O `&` (~` F)) (openI open_O (closed_openC closed_F)) (conj Oz outside)).
have empty : D `&` (O `&` (~` F)) = set0.
  by apply/seteqP; split=> w; [move=> [Dw [_ wF]]; exact: False_rect _ (wF (arc_F w Dw))|case].
by rewrite (@mass (O `&` (~` F)) (fun _ hz => hz.1)) empty (measure_empty (@hausdorff_measure_is_measure R X 1)) mule0.
Qed.

End StraightArcSupport.
