(** Federer (1969), 5.2.15, pp. 555–556: auxiliary facts for the
    equation satisfied by the difference quotients f_nu in the case
    q = 2. Continuity is preserved by translations of the argument and
    by the inner product with a fixed element; the average over
    0 <= s <= 1 of a continuous function along segments depending
    continuously on x is continuous in x, by the uniform continuity
    near the compact segment, 3.1.11, p. 221; the fundamental theorem
    along a segment, 3.1.11, pp. 220–221, holds for the coordinates of
    a map of class 1 on R^m; finite sums of integrable functions are
    integrable, 2.4.4, p. 81; closed balls are compact, 2.2.3, p. 62. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric InnerProductUP
  InnerNorm InnerMetric InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanCoordinateMetric
  FieldCoordinateFunctional RealMetricBackground NormClosureLaws
  NormMetricScaleContinuity CompactNearbyUniformContinuity
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityLinearMaps
  NormDifferentialDirectional NormDifferentialFiniteCalculus
  NormDifferentialAffineLine MetricClosedBalls CoveringFamilyUP
  SubmanifoldCompactChartExistence EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic LatticeL1ApproximationLaws
  PartialFunctionUP CurrentMapDifferential SegmentAverage
  SegmentAverageCalculus DifferenceQuotientBasics.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityQ2Tools.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation D := (@current_map_differential R m k).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).

(** Source for [regularity_class_zero_translate]: continuity is
    preserved by the translation x |-> x + c of the argument, Federer
    3.1.1, p. 210, as used for psi(x + t e_i) in 5.2.15, p. 555. *)
Lemma regularity_class_zero_translate (Z : lmodType R) (NZ : Z -> R)
    (A : X -> Prop) (g : X -> Z) (c : X) :
  norm_class_zero NX NZ A g ->
  norm_class_zero NX NZ (fun x => A (x + c)) (fun x => g (x + c)).
Proof.
move=> hg a ha; have [[r [hr hrA]] hc] := hg _ ha; split.
  by exists r; split=> // u hu; rewrite addrAC; exact: hrA.
move=> e he; have [d [hd hD]] := hc e he; exists d; split=> // u hu hud.
by rewrite addrAC; apply: hD=> //; rewrite -addrAC.
Qed.

(** Source for [regularity_inner_class_zero]: x |-> g(x) . c is
    continuous for continuous g, by the Cauchy–Schwarz inequality of
    Federer 1.7.9, p. 35. *)
Lemma regularity_inner_class_zero (A : X -> Prop) (g : X -> H) (c : H) :
  norm_class_zero NX NH A g ->
  norm_class_zero NX NS A (fun x => (Q (g x) c : R^o)).
Proof.
move=> hg a ha; split; first exact: (hg a ha).1.
move=> e he.
have h0 := inner_norm_nonnegative hH c.
have hc1 : 0 < NH c + 1 by lra.
have [d [hd hD]] := (hg a ha).2 (e / (NH c + 1)) (divr_gt0 he hc1).
exists d; split=> // u hu hud.
have hb := hD u hu hud; rewrite ltr_pdivlMr // in hb.
have -> : Q (g (a + u)) c - Q (g a) c = Q (g (a + u) - g a) c.
  rewrite (bilDl (inner_bilinear hH)) -[- g a]scaleN1r.
  by rewrite (bilZl (inner_bilinear hH)) scaleN1r.
apply: le_lt_trans (inner_cauchy hH _ _) _; apply: le_lt_trans hb.
apply: ler_wpM2l; first exact: inner_norm_nonnegative.
by rewrite lerDl ler01.
Qed.

(** Source for [regularity_average_class_zero]: Federer 5.2.15,
    p. 555, the average over 0 <= s <= 1 of F(a(x) + s v(x)) is
    continuous in x for continuous F, a and v; the modulus of
    continuity of F is uniform near the compact segment
    {a(x0) + s v(x0) : 0 <= s <= 1}, 3.1.11, p. 221. *)
Lemma regularity_average_class_zero (Z : lmodType R) (NZ : Z -> R)
    (hNZ : is_real_norm NZ) (V : set Z) (F : Z -> R^o) (W : set X)
    (a v : X -> Z) :
  norm_class_zero NZ NS V F -> norm_class_zero NX NZ W a ->
  norm_class_zero NX NZ W v ->
  (forall x, W x -> forall s, 0 <= s <= 1 -> V (a x + s *: v x)) ->
  norm_class_zero NX NS W
    (fun x => (segment_average (fun s => F (a x + s *: v x)) : R^o)).
Proof.
move=> hF ha hv hseg x0 hx0; split; first exact: (ha x0 hx0).1.
move=> e he.
pose M := real_norm_metric_space hNZ.
pose c := fun s : real_line_metric R => (a x0 + s *: v x0 : M).
have hc : continuous c.
  move=> s; apply: (@continuous_comp _ _ _
    (fun s : real_line_metric R => (s *: v x0 : M))
    (fun z : M => (a x0 + z : M))).
  - exact: real_norm_metric_scalar_orbit_continuous.
  - exact: real_norm_metric_translate_continuous.
have hKc : compact [set z : M | (c @` `[0, 1]) z].
  have h0 : compact (`[0, 1] : set (real_line_metric R)).
    exact: segment_compact.
  exact: (continuous_compact (continuous_subspaceT hc) h0).
have hKV : (c @` `[0, 1]) `<=` V.
  move=> z [s hs <-]; move: hs; rewrite /= in_itv /= => hs.
  exact: hseg.
have he2 : 0 < e / 2 by lra.
have [d [hd hU]] := norm_class_zero_compact_uniform_nearby GS hKc hKV
  hF he2.
have hd2 : 0 < d / 2 by lra.
have [d1 [hd1 h1]] := (ha x0 hx0).2 _ hd2.
have [d2 [hd2' h2]] := (hv x0 hx0).2 _ hd2.
have hreg x : W x -> segment_regular (fun s => F (a x + s *: v x)).
  move=> hx; exists (fun s => V (a x + s *: v x)); split.
    exact: hseg.
  exact: (@norm_class_zero_along_affine_line R Z R^o NZ NS hNZ V F (a x)
    (v x) hF).
exists (Num.min d1 d2); split; first by rewrite lt_min hd1 hd2'.
move=> u hu; rewrite lt_min=> /andP [hu1 hu2].
have hA1 := h1 u hu hu1; have hA2 := h2 u hu hu2.
apply: le_lt_trans (segment_average_dist (M := e / 2) (hreg _ hu)
  (hreg _ hx0) _) _; last by lra.
move=> s hs; apply: ltW; apply: (hU (c s)).
- by exists s=> //; rewrite /= in_itv /=.
- exact: hseg.
have -> : a (x0 + u) + s *: v (x0 + u) - c s =
    (a (x0 + u) - a x0) + s *: (v (x0 + u) - v x0).
  by rewrite /c scalerBr opprD addrACA.
apply: le_lt_trans (real_seminorm_triangle hNZ.1 _ _) _.
rewrite (real_seminorm_scale hNZ.1).
have hs1 : `|s| <= 1 by case/andP: hs=> h0 h1'; rewrite ger0_norm.
have hn := real_seminorm_nonnegative hNZ.1 (v (x0 + u) - v x0).
have : `|s| * NZ (v (x0 + u) - v x0) <= NZ (v (x0 + u) - v x0).
  exact: ler_piMl.
lra.
Qed.

(** Source for [regularity_coordinate_backward]: Federer 5.2.15,
    p. 556, for a map theta of class 1 on R^m and each coordinate j,
    theta_j(x - h) - theta_j(x) = - int_0^1 <h, D theta_j(x - s h)> ds,
    by the fundamental theorem along a segment, 3.1.11, pp. 220–221. *)
Lemma regularity_coordinate_backward (th : X -> Y) (j : 'I_k) (x h : X) :
  norm_class GX GY setT th 1%N ->
  th (x - h) j - th x j =
    - segment_average (fun s => D setT th (x - s *: h) h j).
Proof.
move=> hth.
pose L := @field_coordinate_functional R k j.
have hb : norm_bounded_linear NY NS L.
  exists 1; split; first exact: ler01.
  move=> y; change (`|y j| <= 1 * NY y); rewrite mul1r.
  exact: euclidean_coordinate_norm_bound.
have hcl : norm_class GX GS setT (fun y => th y j) 1%N.
  exact: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS setT
    th L 1%N hb hth).
have [F hF] := (@norm_class_firstP R X R^o NX NS GX GS setT
  (fun y => th y j)).1 hcl.
have hFD y : F y = hom_comp L (D setT th y).
  have h1 := norm_class_one_differential hF (a := y) Logic.I.
  have h2 := norm_differential_postcompose GX (norm_class_one_differential
    (current_map_differential_class_one_field hth) (a := y) Logic.I) hb.
  exact: (norm_differential_unique GX GS h1 h2).
have hdiff := @segment_class_one_backward_difference R X NX GX setT
  (fun y => th y j) F hF x h (fun _ _ => Logic.I).
rewrite /= in hdiff; rewrite hdiff; congr (- _).
by apply: segment_average_ext=> s _; rewrite hFD hom_compE.
Qed.

(** Source for [regularity_integral_sum]: the integral of a finite
    sum of integrable functions is the sum of their integrals, Federer
    2.4.4, p. 81. *)
Lemma regularity_integral_sum (J : Type) (r : seq J) (F : J -> X -> R)
    (a : J -> R) :
  (forall q, is_measure_integral mu (real_total_integrand (F q))
    (a q)%:E) ->
  is_measure_integral mu
    (real_total_integrand (fun x => \sum_(q <- r) F q x))
    (\sum_(q <- r) a q)%:E.
Proof.
move=> hF; elim: r=> [|q r ih].
  rewrite big_nil.
  have -> : (fun x => \sum_(q <- [::]) F q x) = (fun _ => 0).
    by apply: funext=> x; rewrite big_nil.
  exact: real_total_zero_integral hm.
rewrite big_cons.
have -> : (fun x => \sum_(j <- q :: r) F j x) =
    (fun x => F q x + \sum_(j <- r) F j x).
  by apply: funext=> x; rewrite big_cons.
have hh := real_total_integral_add hm (hF q) ih. exact: hh.
Qed.

(** Source for [regularity_closed_ball_compact]: closed balls of
    R^m are compact, Federer 2.2.3, p. 62, for the norm topology. *)
Lemma regularity_closed_ball_compact (b : T) (r : R) :
  @compact NT (metric_closed_ball b r).
Proof.
have h := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m))
  (@euclidean_inner_closed_ball_compact R m b r).
change (@compact NT ((fun x : X => x) @` metric_closed_ball b r)) in h.
by rewrite image_id in h.
Qed.

(** Source for [regularity_closed_ball_open_ball]: B(b, r) is a
    subset of U(b, s) for r < s, Federer 2.8.1, p. 141. *)
Lemma regularity_closed_ball_open_ball (b : T) (r s : R) :
  r < s -> metric_closed_ball b r `<=` metric_open_ball b s.
Proof.
move=> hrs y; rewrite /metric_closed_ball /metric_open_ball /= => hy.
exact: le_lt_trans hy hrs.
Qed.
End RegularityQ2Tools.
