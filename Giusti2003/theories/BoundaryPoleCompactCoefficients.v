(** Giusti (2003), section 8.5 and the regular-boundary argument
    in section 10.3. Choose uniform bounds for the chart matrix and
    its differentiated entries on one compact set at the pole. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit
  FiniteCoordinates EuclideanCoordinateMetric InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP CurrentMapDifferential
  MetricLipschitzCompactImage LipschitzUP CoveringFamilyUP SphereIntegralParametric.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryHalfBall
  BallBoundaryChartLipschitz BallBoundaryChartImage BallBoundaryChartInverse BallBoundaryChartCoefficient.
From Giusti2003 Require Import BoundaryChartCompactPatch BoundaryPoleCubeGeometry BoundaryChartGradientCoefficient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPoleCompactCoefficients.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation e := (@coordinate_basis R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation D := (@current_map_differential R m m strip chart).
Local Notation a l q x := (D x (e l) q).
Local Notation p := (chart (0:X)).
Local Notation B s := (metric_open_ball p s `&` metric_open_ball (0:E) r).

Theorem giusti_10_13_pole_compact_coefficients :
  exists (K : set E) (Da : 'I_m -> 'I_m -> 'I_m -> X -> Hom X R^o) C L0 L1,
    compact K /\ K p /\ K `<=` small /\ small `<=` strip /\
    (forall s, 0 < s -> 3*s <= r/3 -> B s `<=` K) /\
    0 <= C /\ 0 <= L0 /\ 0 <= L1 /\
    (forall l q x, K x -> `|a l q x| <= 3) /\
    (forall l q x y, K x -> K y -> `|a l q x-a l q y| <= L0*NX (x-y)) /\
    (forall i l q x, strip x -> has_norm_differential NX NS strip (fun y => a l q y) x (Da i l q x)) /\
    (forall i l q, `|Da i l q p (e i)| <= C) /\
    forall i l q x y, K x -> K y -> `|Da i l q x (e i)-Da i l q y (e i)| <= L1*NX (x-y).
Proof.
pose K0 := [set x : E | NX x <= r/3].
pose K := chart @` K0.
have [hK0 [_ hK00]] := @giusti_10_13_chart_compact_round_patch R n r hr.
have h12 : r/3 < r/2.
  have he : r/2 = r/3+r/6 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite he ltrDl divr_gt0 ?ltr0n.
have h23 : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl.
have hSmall0 x (hx : K0 x) : small x.
  pose y := @euclidean_split R n x.
  have hJ : `|@euclidean_join R n y:E| < r/2.
    rewrite /y euclidean_splitK inner_norm_topologyE.
    exact: le_lt_trans hx h12.
  exact: (@giusti_8_5_flat_half_ball_coordinates R n r y.1 y.2 hJ).1.
have hChartLip := @giusti_8_5_ball_chart_lipschitz R n r hr.
have hLip : is_metric_lipschitz K0 chart.
  exists 3; split; first by rewrite ltr0n.
  split; first exact (ler0n R 3).
  by move=> x y hx hy; exact: hChartLip.2 x y (hSmall0 x hx) (hSmall0 y hy).
have hK : compact K := @metric_lipschitz_compact_image R E E K0 chart hK0 hLip.
have hKp : K p by exists (0:X).
have hKS : K `<=` small.
  move=> x [y hy <-].
  exact: (@giusti_8_5_smaller_strip_preserved R n r y (hSmall0 y hy)).
have hStrip : small `<=` strip by move=> x hx; exact: lt_trans hx h23.
have hKD : K `<=` strip := subset_trans hKS hStrip.
have hPatch s (hs : 0 < s) (hS : 3*s <= r/3) : B s `<=` K.
  have hS0 := le_lt_trans hS h12.
  have [_ [_ [hFlat _]]] := @giusti_10_13_pole_ball_chart_half_cube R n r hr s hs hS0.
  move=> x hx.
  have hx0 : (chart @` B s) (chart x) by exists x.
  have [_ hf] := @hFlat (chart x) hx0.
  exists (chart x); last exact: giusti_8_5_ball_boundary_chart_involutive.
  exact: le_trans (ltW hf) hS.
pose J := [the finType of ('I_m * 'I_m * 'I_m)%type].
have hEach (q : J) : exists p0 : (X -> Hom X R^o)*R*R,
    0 <= p0.1.2 /\ 0 <= p0.2 /\
    (forall x, strip x -> has_norm_differential NX NS strip (fun y => a q.1.2 q.2 y) x (p0.1.1 x)) /\
    (forall x y, K x -> K y -> `|a q.1.2 q.2 x-a q.1.2 q.2 y| <= p0.1.2*NX (x-y)) /\
    forall x y, K x -> K y -> `|p0.1.1 x (e q.1.1)-p0.1.1 y (e q.1.1)| <= p0.2*NX (x-y).
  have [da [L0 [L1 hA]]] := @giusti_10_13_chart_gradient_coefficient_derivative R n r hr q.1.2 q.2 q.1.1 K hK hKD.
  by exists (da,L0,L1).
have [f hf] := choice hEach.
pose Da i l q := (f (i,l,q)).1.1.
pose C := \sum_(q : J) `|(f q).1.1 p (e q.1.1)|.
pose L0 := \sum_(q : J) (f q).1.2.
pose L1 := \sum_(q : J) (f q).2.
have hC0 : 0 <= C by apply: sumr_ge0=> q _; exact: normr_ge0.
have hL0 : 0 <= L0 by apply: sumr_ge0=> q _; exact: (hf q).1.
have hL1 : 0 <= L1 by apply: sumr_ge0=> q _; exact: (hf q).2.1.
have hSum (g : J -> R) q : (forall p0, 0 <= g p0) -> g q <= \sum_j g j.
  move=> hg; rewrite (bigD1 q) //= lerDl.
  by apply: sumr_ge0=> j _; exact: hg.
exists K,Da,C,L0,L1.
split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
split.
- move=> l q x hx.
  have hD0 := @current_map_differential_actual R m m strip chart
    (@giusti_8_5_ball_boundary_chart_regular R n r hr) x (@hKD x hx).
  have h := @giusti_8_5_spherical_differential_norm R n r hr x (D x) hD0 (@hKS x hx) (e l).
  rewrite coordinate_basis_inner_norm mulr1 in h.
  exact: le_trans (@euclidean_coordinate_norm_bound R m q (D x (e l))) h.
split.
- move=> l q x y hx hy.
  have h := (hf (ord0,l,q)).2.2.2.1 x y hx hy.
  apply: le_trans h (@ler_wpM2r R _ (inner_norm_nonnegative hX (x-y)) _ _ _).
  by apply: (@hSum (fun j => (f j).1.2) (ord0,l,q)); move=> j; exact: (hf j).1.
split; first by move=> i l q x hx; exact: ((hf (i,l,q)).2.2.1 x hx).
split.
- move=> i l q.
  exact: (@hSum (fun j => `|(f j).1.1 p (e j.1.1)|) (i,l,q) (fun j => normr_ge0 _)).
move=> i l q x y hx hy.
have h := (hf (i,l,q)).2.2.2.2 x y hx hy.
apply: le_trans h (@ler_wpM2r R _ (inner_norm_nonnegative hX (x-y)) _ _ _).
by apply: (@hSum (fun j => (f j).2) (i,l,q)); move=> j; exact: (hf j).2.1.
Qed.
End BoundaryPoleCompactCoefficients.
