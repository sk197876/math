(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.8 (mr:regular), first sentence: if ρ is regular, then the map v in
    3.7 is unique, because H^{n-1} ⌞ ∂U(0, ρ) is positive on non-empty
    relatively open subsets of ∂U(0, ρ).

    The positivity is the assertion H^m(A) > 0 for every non-empty
    relatively open subset A of an m-dimensional submanifold of class 1
    of R^n, made in the proof of Federer 4.1.31(2), p. 390
    ([submanifold_relative_open_hausdorff_nonzero]), applied to the
    sphere ∂U(0, ρ), an (n - 1)-dimensional submanifold of class 1 of R^n
    for ρ > 0 ([euclidean_origin_sphere_class_one]). The uniqueness: if v
    and v' are maps as in 3.6, then u = v and u = v' at H^{n-1} almost all
    points of ∂U(0, ρ); the points x of ∂U(0, ρ) with v(x) ≠ v'(x) form a
    relatively open subset of ∂U(0, ρ), because v and v' are continuous
    on ∂U(0, ρ); this subset is H^{n-1} null, hence empty. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric MetricClosedBalls
  HomInner EuclideanHomInnerCharts HausdorffMeasure MeasureUP
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  InnerNormTopologyAdapters EuclideanSubmanifoldUP
  SubmanifoldHausdorffOpenMass EuclideanBallGaussGeometry.
From Kolasinski2026 Require Import HsysNotation HsysPushSetting
  HsysPushBounds HsysC1c HsysSphereValues HsysRegular.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularUnique.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation HM := (@hausdorff_measure R T (n - 1)).

(** Source for [hsys_sphere_open_positive]: Kolasiński (2026), 3.8:
    H^{n-1} ⌞ ∂U(0, ρ) is positive on non-empty relatively open subsets
    of ∂U(0, ρ); such a subset is ∂U(0, ρ) ∩ O with O open in R^n, and
    (H^{n-1} ⌞ ∂U(0, ρ))(O) = H^{n-1}(∂U(0, ρ) ∩ O) (Federer 2.1.2,
    p. 54). For n ≥ 1 and ρ > 0 this is Federer 4.1.31, p. 390, proof
    of (2), for the (n - 1)-dimensional submanifold ∂U(0, ρ) of class 1;
    for n = 0 the sphere ∂U(0, ρ) is empty. *)
Lemma hsys_sphere_open_positive (rho : R) (O : set T) :
  0 < rho -> open O -> hsys_sphere rho `&` O !=set0 ->
  (0 < measure_restrict HM (hsys_sphere rho) O)%E.
Proof.
move=> hrho hO [a [ha hOa]]; rewrite /measure_restrict.
rewrite lt_neqAle (measure_nonnegative (hausdorff_measure_is_measure _ _)).
rewrite andbT eq_sym; apply/eqP.
have hOX := (inner_norm_openP hX O).1 hO.
move: O a hO hOX ha hOa; case: n => [|j] O a _ hOX ha hOa.
  have a0 : a = 0 by apply/ffunP => -[].
  move: ha; rewrite /hsys_sphere /= a0 inner_norm0 => /esym/eqP.
  by rewrite gt_eqF.
rewrite subSS subn0.
exact: (submanifold_relative_open_hausdorff_nonzero
  (euclidean_origin_sphere_class_one hrho) hOX ha hOa).
Qed.

(** Source for [hsys_regular_unique]: Kolasiński (2026), 3.8
    (mr:regular): if ρ is regular, then the map v in 3.7 is unique,
    because H^{n-1} ⌞ ∂U(0, ρ) is positive on non-empty relatively open
    subsets of ∂U(0, ρ) ([hsys_sphere_open_positive]). If v and v' are
    maps as in 3.6, x ∈ ∂U(0, ρ) and v(x) ≠ v'(x), then the continuity
    of v and v' on ∂U(0, ρ) yields ε > 0 with v(y) ≠ v'(y) whenever
    y ∈ ∂U(0, ρ) and |y - x| < ε; this relatively open set is contained
    in the union of the H^{n-1} null sets of the points of ∂U(0, ρ) at
    which u ≠ v or u ≠ v' (Federer 2.3.1, p. 72), a contradiction. *)
Lemma hsys_regular_unique (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z)
    (rho : R) (v v' : X -> Z) :
  hsys_regular H u Du rho ->
  hsys_sphere_trace H u Du rho v -> hsys_sphere_trace H u Du rho v' ->
  forall x, hsys_sphere rho x -> v x = v' x.
Proof.
move=> [/andP[hrho _] _] [hc hae _ _] [hc' hae' _ _] x hx.
apply: contrapT => hne.
pose d := mdist (v x : TZ) (v' x : TZ).
have hd : 0 < d / 2 by rewrite divr_gt0 // mdist_gt0; apply/eqP.
have hball (w : X -> Z) : {within (hsys_sphere rho : set T),
    continuous (w : T -> TZ)} ->
    nbhs (x : T) (fun y => hsys_sphere rho y ->
      mdist (w x : TZ) (w y : TZ) < d / 2).
  move=> /subspace_continuousP /(_ x hx) hw.
  have : nbhs (w x : TZ) [set z : TZ | mdist (w x : TZ) z < d / 2].
    by apply/(metricType_numDomainType.nbhs_mdistP (w x : TZ)); exists (d / 2).
  by move/hw.
have [e he hxe] := (metricType_numDomainType.nbhs_mdistP (x : T) _).1
  (filterI (hball v hc) (hball v' hc')).
have hpos := @hsys_sphere_open_positive rho [set y : T | mdist (x : T) y < e]
  hrho (metric_open_ball_open _ _).
have hne' : hsys_sphere rho `&` [set y : T | mdist (x : T) y < e] !=set0.
  by exists x; split=> //=; rewrite mdistxx.
have hm := hausdorff_measure_is_measure T (n - 1).
suff : HM (hsys_sphere rho `&` [set y : T | mdist (x : T) y < e]) = 0%E.
  by move=> h0; move: (hpos hne'); rewrite /measure_restrict h0 ltxx.
apply: (measure_null_subset hm _ (measure_null_union hm hae hae')).
move=> y [hy hye].
have [hvy hv'y] : mdist (v x : TZ) (v y : TZ) < d / 2 /\
    mdist (v' x : TZ) (v' y : TZ) < d / 2.
  by have [h1 h2] := hxe y hye; split; [exact: h1 | exact: h2].
have hvv : v y <> v' y.
  move=> hyy.
  have hle : d <= mdist (v x : TZ) (v y : TZ) + mdist (v' x : TZ) (v' y : TZ).
    by rewrite /d (metric_sym (v' x : TZ)) -hyy; exact: metric_triangle.
  have := le_lt_trans hle (ltrD hvy hv'y).
  by rewrite -splitr ltxx.
case: (pselect (u y = v y)) => huv; last by left.
by right; split=> // huv'; apply: hvv; rewrite -huv.
Qed.

End RegularUnique.
