(** Supporting results for Allard (1972), 3.3, printed p. 430; blueprint
    al:3.3, for M = U = R^n. Let W be a Radon measure over R^n, and let nu be
    a Borel regular measure over R^n with nu ≤ W which vanishes outside a
    closed ball B(0, j). Then there is a nonnegative real function g with
    ∫ g dW = nu(R^n) such that nu(B(x, r)) / W(B(x, r)) → g(x) as r → 0+ for
    W almost all x ([allard_weight_derivative]). The proof applies the
    Radon–Nikodym theorem of Federer 2.9.2 and 2.9.5–2.9.7, pp. 153–156, to
    nu and W ⌞ B(0, j + 2), with the centred closed balls as Vitali relation
    (Federer 2.8.18, p. 152). Moreover W(B(x, r)) > 0 for every r > 0 and W
    almost all x (Federer 2.9.15, p. 160; [allard_weight_positive_balls]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality functions reals constructive_ereal topology normedtype lra.
From Federer Require Import EuclideanInnerProduct InnerMetric
  PartialZeroExtension PartialExtendedOrderLoci MeasureUP MeasureBasic
  MeasureSplit MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureAbsoluteContinuity BorelRegularMeasureUP BorelRegularRestriction
  TopologicalBorel MetricClosedBalls EuclideanClosedBallCompact
  MeasureDerivationContext FiniteEuclideanDerivationContext NullBallLocus
  PositiveRadiusLimits PositiveRadiusFiniteApproximation DerivationMeasurable
  MeasurableFunctionUP MeasureIntegralUP SummableRealFunctionUP
  RealFiniteDensityIntegral MeasureStepIntegralIdentification
  CharacteristicFunctionUP MeasureFiniteCharacteristicIntegral
  RestrictedIntegralIdentity MeasurableAlmostModification
  MeasureIntegralGraphEquivalence MeasurableTotalLimits MeasurableTotalPiecewise
  MeasurableTotalBasic RealTotalMeasurabilityProjection RealMetricBackground.
From Allard Require Import AllardDensityIdentification
  AllardRectifiabilityCriterion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RadiusLimits.
Variable R : realType.

(** Source for [allard_radius_cvg]: the limit as r → 0+ in Allard 3.3,
    p. 430, from its ε–δ form. Supporting lemma. *)
Lemma allard_radius_cvg (f : R -> R) (L : R) :
  (forall e, 0 < e -> exists d, 0 < d /\
    forall r, 0 < r < d -> `|f r - L| <= e) ->
  f r @[r --> 0^'+] --> L.
Proof.
move=> h; apply/(@cvgrPdist_le _ R^o)=> e he.
have [d [hd hr]] := h e he.
near=> r; rewrite distrC; apply: hr; apply/andP; split.
- near: r; exact: nbhs_right_gt.
- near: r; exact: nbhs_right_lt.
Unshelve. all: by end_near.
Qed.

End RadiusLimits.

Section WeightDerivative.
Variable R : realType.
Variable n : nat.
Local Notation RnM := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation cball j := (metric_closed_ball (0 : RnM) j%:R).
Local Notation cb x r := (metric_closed_ball (x : RnM) r).

(** Source for [allard_ball_outside]: by the triangle inequality, if
    |x| > j + 1 and r < 1, then B(x, r) does not meet B(0, j). Supporting
    lemma. *)
Lemma allard_ball_outside (x : RnM) (j : nat) (r : R) :
  ~ cball j.+1 x -> r < 1 -> cb x r `<=` ~` cball j.
Proof.
move=> hx hr z hz hzj; apply: hx.
have ht := metric_triangle (0 : RnM) z x.
have hs := metric_sym z x.
move: hzj hz; rewrite /metric_closed_ball /= -natr1 => hzj hz; lra.
Qed.

(** Source for [allard_ratio_fine]: for finite a and b with a = 0 whenever
    b = 0, the extended quotient a / b of Federer 2.9.1, p. 153, is the real
    quotient of the finite values. Supporting lemma. *)
Lemma allard_ratio_fine (a b : \bar R) :
  a \is a fin_num -> b \is a fin_num -> (b = 0%E -> a = 0%E) ->
  (a / b)%E = (fine a / fine b)%:E.
Proof.
move=> ha hb hab; have [b0|bn0] := eqVneq b 0%E.
  by rewrite b0 (hab b0) /= mul0e mul0r.
clear hab; move: ha hb bn0; case: a=> // a _; case: b=> // b _ hb0 /=.
have hb : (b == 0) = false by apply/negbTE; move: hb0; apply: contra=> /eqP ->.
by rewrite inver hb -EFinM.
Qed.

Variable W : set RnM -> \bar R.
Hypothesis hWm : is_measure W.

(** Source for [allard_ae_balls]: an assertion holds W almost everywhere if
    it holds W almost everywhere on each closed ball B(0, j), since these
    balls cover R^n (Federer 2.3.1, p. 72). Supporting lemma. *)
Lemma allard_ae_balls (P : set RnM) :
  (forall j : nat, measure_almost_everywhere W [set x | cball j x -> P x]) ->
  measure_almost_everywhere W P.
Proof.
move=> h.
have hc := measure_almost_everywhere_countable hWm (D := [set: nat])
  (P := fun j => [set x | cball j x -> P x]) (countableP _) (fun j _ => h j).
apply: (measure_almost_everywhere_mono hWm _ hc)=> x hx.
apply: (hx (Num.bound (mdist (0 : RnM) x)) I).
exact/ltW/(archi_boundP (mdist_ge0 _ _)).
Qed.

Hypotheses (hWb : is_borel_regular_measure W)
  (hWfin : forall K : set RnM, compact K -> (W K < +oo)%E).

(** Source for [allard_ball_measure_facts]: Federer 2.1.2, p. 54, and
    2.2.3, p. 61: W ⌞ B(0, j) is a finite Borel regular measure, and B(0, j)
    is W measurable. Supporting lemma. *)
Lemma allard_ball_measure_facts (j : nat) :
  [/\ is_measure (measure_restrict W (cball j)),
    is_borel_regular_measure (measure_restrict W (cball j)),
    (measure_restrict W (cball j) setT < +oo)%E
    & measure_measurable W (cball j)].
Proof.
split.
- exact: measure_restrict_is_measure hWm _.
- apply: (borel_regular_restrict_borel hWm hWb).
  exact: closed_borel_set (@metric_closed_ball_closed R RnM (0 : RnM) j%:R).
- rewrite /measure_restrict setIT.
  exact: hWfin (@euclidean_closed_metric_ball_compact R n 0 _).
- apply: (borel_regular_borel_measurable hWm hWb).
  exact: closed_borel_set (@metric_closed_ball_closed R RnM (0 : RnM) j%:R).
Qed.

(** Source for [allard_weight_positive_balls]: Federer 2.9.15, p. 160: for
    W almost all x, W(B(x, r)) > 0 for every r > 0, since the points with a
    null centred ball form a W ⌞ B(0, j + 1) null set. Supporting lemma. *)
Lemma allard_weight_positive_balls :
  measure_almost_everywhere W
    [set x | forall r, 0 < r -> (0 < W (cb x r))%E].
Proof.
apply: allard_ae_balls=> j.
have [hlm hlb hlf _] := allard_ball_measure_facts j.+1.
pose lam := measure_restrict W (cball j.+1).
have hctx := @finite_euclidean_centered_derivation_context R n lam hlm hlb hlf.
have hnull : W (cball j.+1 `&` measure_null_ball_points lam) = 0%E :=
  measure_null_ball_points_null hctx.
rewrite /measure_almost_everywhere.
apply: (measure_null_subset hWm _ hnull)=> x hx.
have hjx : cball j x.
  by apply: contrapT=> hjx; apply: hx=> hj; exfalso; exact: hjx hj.
have [r [hr hW0]] : exists r, 0 < r /\ W (cb x r) = 0%E.
  apply: contrapT=> hne; apply: hx=> _ r hr.
  rewrite lt0e (measure_nonnegative hWm) andbT.
  by apply/eqP=> h0; apply: hne; exists r.
split; first exact: allard_closed_ball_mono hjx.
exists (Num.min r 1); split; first by rewrite lt_min hr ltr01.
rewrite /lam /measure_restrict.
apply: (measure_null_subset hWm _ hW0)=> z [_ hz].
by apply: le_trans hz _; rewrite ge_min lexx.
Qed.

(** Source for [allard_weight_derivative]: Federer 2.8.18, p. 152, 2.9.2
    and 2.9.5–2.9.7, pp. 153–156, as used in the proof of Allard 3.3,
    p. 430: if nu is Borel regular, nu ≤ W and nu vanishes outside B(0, j),
    then there is g ≥ 0 with ∫ g dW = nu(R^n) and, for W almost all x,
    nu(B(x, r)) / W(B(x, r)) → g(x) as r → 0+. The derivative is taken with
    respect to the finite measure W ⌞ B(0, j + 2); it vanishes almost
    everywhere outside B(0, j + 1). Supporting lemma. *)
Lemma allard_weight_derivative (nu : set RnM -> \bar R) (j : nat) :
  is_measure nu -> is_borel_regular_measure nu ->
  (forall A, (nu A <= W A)%E) -> nu (~` cball j) = 0%E ->
  exists g : RnM -> R, [/\ forall x, 0 <= g x,
    is_measure_integral W (real_total_integrand g) (nu setT) &
    measure_almost_everywhere W [set x | forall e, 0 < e -> exists d,
      0 < d /\ forall r, 0 < r < d ->
        `|fine (nu (cb x r)) / fine (W (cb x r)) - g x| <= e]].
Proof.
move=> hnm hnb hle hout.
have [hlm hlb hlf hCm] := allard_ball_measure_facts j.+2.
pose C := cball j.+2.
pose lam := measure_restrict W C.
have hsplit A : (nu A <= W (A `&` cball j))%E.
  have hsub : A `<=` (A `&` cball j) `|` ~` cball j.
    by move=> x hx; have [hj|hj] := pselect (cball j x); [left|right].
  apply: le_trans (measure_binary_cover hnm hsub) _.
  by rewrite hout adde0; exact: hle.
have hjC : cball j `<=` C.
  move=> x hx; apply: allard_closed_ball_mono.
  exact: allard_closed_ball_mono hx.
have hnf : (nu setT < +oo)%E.
  apply: le_lt_trans (hsplit setT) _; rewrite setTI.
  exact: hWfin (@euclidean_closed_metric_ball_compact R n 0 _).
have hac : is_absolutely_continuous_measure nu lam.
  move=> A hA; apply/eqP; rewrite eq_le (measure_nonnegative hnm) andbT.
  apply: le_trans (hsplit A) _; rewrite -hA /lam /measure_restrict.
  by apply: (measure_mono hWm)=> x [hx hj]; split=> //; exact: hjC hj.
have [g0 [hg0 [hdens hD]]] :=
  allard_finite_absolute_continuous_density hlm hlb hlf hnm hnb hnf hac.
have hctx := @finite_euclidean_centered_derivation_context R n lam hlm hlb hlf.
have hnder : is_derivation_measure nu.
  constructor=> // A _.
  exact: le_lt_trans (measure_mono hnm (subsetT A)) hnf.
have hg0m : is_measure_measurable_function lam (real_total_integrand g0).
  apply: (measurable_function_almost_equal hlm (federer_2_9_6 hctx hnder)).
  apply: (measure_almost_everywhere_mono hlm _ hD)=> x hx.
  by exists (g0 x)%:E; split=> //; exact/real_total_integrand_graph.
have hg0p : measure_almost_everywhere lam
    (partial_extended_nonnegative_locus (real_total_integrand g0)).
  apply: (measure_almost_everywhere_mono hlm _
    (measure_almost_everywhere_true hlm))=> x _.
  exists (g0 x)%:E; split; first exact/real_total_integrand_graph.
  by rewrite lee_fin.
have hone : is_characteristic_function [set: RnM] (fun _ : RnM => (1 : R)).
  by split=> // x /(_ I).
have hTn : measure_measurable nu setT.
  apply: (borel_regular_borel_measurable hnm hnb).
  exact: closed_borel_set (@closedT RnM).
have hTl : measure_measurable lam setT.
  apply: (borel_regular_borel_measurable hlm hlb).
  exact: closed_borel_set (@closedT RnM).
have h1 : is_measure_integral nu (real_total_integrand (fun _ : RnM => 1 * 1))
    (1%:E * nu setT)%E.
  exact: (@measure_positive_characteristic_integral R RnM nu hnm setT
    (fun _ => 1) 1 hone hTn ltr01).
have hl1 : is_measure_integral lam (real_total_integrand (fun _ : RnM => 1 * 1))
    (1%:E * lam setT)%E.
  exact: (@measure_positive_characteristic_integral R RnM lam hlm setT
    (fun _ => 1) 1 hone hTl ltr01).
have hm1 := hl1.1.
rewrite mul1e in h1.
have h2 := (@real_finite_density_integral_iff R RnM lam nu hlm g0
  (fun _ => 1 * 1) hdens hg0m hg0p hm1 (nu setT)).1 h1.
have h3 := (@restricted_integral_zero_extension_iff R RnM W hWm C _ _ hCm).1 h2.
pose g x := if `[< C x >] then g0 x else 0.
have hgC x : C x -> g x = g0 x by move=> hx; rewrite /g asboolT.
have hgN x : ~ C x -> g x = 0 by move=> hx; rewrite /g asboolF.
have hint : is_measure_integral W (real_total_integrand g) (nu setT).
  apply: (measure_integral_graph_equivalent _ h3)=> x y.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph.
  split.
  - case=> [[hx <-]|[hx ->]]; first by rewrite (hgC x hx) !mul1r.
    by rewrite (hgN x hx).
  - move=> <-; have [hx|hx] := pselect (C x).
    + by left; split=> //; rewrite (hgC x hx) !mul1r.
    + by right; split=> //; rewrite (hgN x hx).
pose Q := [set x | forall e, 0 < e -> exists d, 0 < d /\ forall r, 0 < r < d ->
  ((g0 x - e)%:E <= nu (cb x r) / lam (cb x r) <= (g0 x + e)%:E)%E].
have hQ : measure_almost_everywhere lam Q.
  apply: (measure_almost_everywhere_mono hlm _ hD)=> x hx e he.
  have [hU hL] := allard_centered_finite_derivate_radius_limits
    (derivation_context_measure hctx) hx.
  have hU' : (positive_radius_upper_limit
      (fun r => nu (cb x r) / lam (cb x r)) <= (g0 x)%:E)%E by rewrite hU.
  have hL' : ((g0 x)%:E <= positive_radius_lower_limit
      (fun r => nu (cb x r) / lam (cb x r)))%E by rewrite hL.
  have [d1 [hd1 h1']] := positive_radius_upper_finite_approximation hU' he.
  have [d2 [hd2 h2']] := positive_radius_lower_finite_approximation hL' he.
  exists (Num.min d1 d2); split; first by rewrite lt_min hd1 hd2.
  move=> r /andP [hr hrd]; move: hrd; rewrite lt_min=> /andP [hr1 hr2].
  apply/andP; split.
  - by apply: h2'; rewrite hr hr2.
  - by apply: h1'; rewrite hr hr1.
have hnB x r : r < 1 -> ~ cball j.+1 x -> nu (cb x r) = 0%E.
  move=> hr hx; apply: (measure_null_subset hnm _ hout).
  exact: allard_ball_outside hx hr.
have hae : measure_almost_everywhere W [set x | forall e, 0 < e -> exists d,
    0 < d /\ forall r, 0 < r < d ->
      `|fine (nu (cb x r)) / fine (W (cb x r)) - g x| <= e].
  have hQW : W (C `&` ~` Q) = 0%E := hQ.
  rewrite /measure_almost_everywhere.
  apply: (measure_null_subset hWm _ hQW)=> x hnx.
  apply: contrapT=> hxQ; apply: hnx=> e he.
  have [hx|hx] := pselect (C x); last first.
    have hx1 : ~ cball j.+1 x.
      by move=> h; apply: hx; exact: allard_closed_ball_mono h.
    exists 1; split; first exact: ltr01.
    move=> r /andP [hr hr1].
    rewrite (hnB x r hr1 hx1) (hgN x hx) /= mul0r subr0 normr0.
    exact: ltW.
  have hQx : Q x by apply: contrapT=> h; apply: hxQ; split.
  have [hx1|hx1] := pselect (cball j.+1 x).
    have [d [hd hdr]] := hQx e he.
    exists (Num.min d 1); split; first by rewrite lt_min hd ltr01.
    move=> r /andP [hr hrd1]; move: hrd1; rewrite lt_min=> /andP [hrd hr1].
    have hBC : cb x r `<=` C := allard_closed_ball_inside hx1 (ltW hr1).
    have hlB : lam (cb x r) = W (cb x r).
      by rewrite /lam /measure_restrict setIidr.
    have hWf : W (cb x r) \is a fin_num.
      rewrite ge0_fin_numE ?(measure_nonnegative hWm) //.
      exact: hWfin (@euclidean_closed_metric_ball_compact R n x r).
    have hnfin : nu (cb x r) \is a fin_num.
      rewrite ge0_fin_numE ?(measure_nonnegative hnm) //.
      apply: le_lt_trans (hle _) _.
      exact: hWfin (@euclidean_closed_metric_ball_compact R n x r).
    have hz : W (cb x r) = 0%E -> nu (cb x r) = 0%E.
      move=> h0; apply/eqP; rewrite eq_le (measure_nonnegative hnm) andbT.
      by rewrite -h0; exact: hle.
    have hrr : 0 < r < d by rewrite hr hrd.
    have := hdr r hrr.
    rewrite hlB (allard_ratio_fine hnfin hWf hz) !lee_fin (hgC x hx).
    by rewrite ler_norml=> /andP [ha hb]; apply/andP; split; lra.
  have hg00 : g0 x = 0.
    apply/eqP; rewrite eq_le (hg0 x) andbT leNgt; apply/negP=> hpos.
    have he2 : 0 < g0 x / 2 by rewrite divr_gt0.
    have [d [hd hdr]] := hQx _ he2.
    pose r := Num.min d 1 / 2.
    have hm : 0 < Num.min d 1 by rewrite lt_min hd ltr01.
    have hr : 0 < r by rewrite /r divr_gt0.
    have hmd : Num.min d 1 <= d by rewrite ge_min lexx.
    have hmo : Num.min d 1 <= 1 by rewrite ge_min lexx orbT.
    have hrd : r < d by rewrite /r; lra.
    have hr1 : r < 1 by rewrite /r; lra.
    have hrr : 0 < r < d by rewrite hr hrd.
    have := hdr r hrr.
    rewrite (hnB x r hr1 hx1) mul0e=> /andP [hlo _].
    have : ((g0 x - g0 x / 2)%:E <= (0 : R)%:E)%E := hlo.
    rewrite lee_fin; lra.
  exists 1; split; first exact: ltr01.
  move=> r /andP [hr hr1].
  rewrite (hnB x r hr1 hx1) (hgC x hx) hg00 /= mul0r subr0 normr0.
  exact: ltW.
exists g; split=> // x.
have [hx|hx] := pselect (C x); first by rewrite (hgC x hx).
by rewrite (hgN x hx).
Qed.

(** Source for [allard_weight_derivative_limit]: the global form of
    [allard_weight_derivative], used in the proof of Allard 3.3, p. 430: if
    nu is Borel regular and nu ≤ W, then for W almost all x the quotient
    nu(B(x, r)) / W(B(x, r)) converges as r → 0+, and its limit is a W
    measurable function of x. The limits obtained on the balls B(0, j) agree
    almost everywhere, and the measurability follows from Federer 2.3.2(6),
    p. 74, for the functions equal to them on B(0, j) and to 0 elsewhere.
    Supporting lemma. *)
Lemma allard_weight_derivative_limit (nu : set RnM -> \bar R) :
  is_measure nu -> is_borel_regular_measure nu -> (forall A, (nu A <= W A)%E) ->
  measure_almost_everywhere W [set x |
    cvg (fine (nu (cb x r)) / fine (W (cb x r)) @[r --> 0^'+])] /\
  is_measure_measurable_function W (real_total_integrand (fun x =>
    lim (fine (nu (cb x r)) / fine (W (cb x r)) @[r --> 0^'+]))).
Proof.
move=> hnm hnb hle.
pose q x r := fine (nu (cb x r)) / fine (W (cb x r)).
have hj (j : nat) : exists G : RnM -> R,
    is_measure_measurable_function W (real_total_integrand G) /\
    measure_almost_everywhere W
      [set x | cball j x -> q x r @[r --> 0^'+] --> G x].
  pose nuj := measure_restrict nu (cball j.+1).
  have hjm : is_measure nuj := measure_restrict_is_measure hnm _.
  have hjb : is_borel_regular_measure nuj.
    apply: (borel_regular_restrict_borel hnm hnb).
    exact: closed_borel_set
      (@metric_closed_ball_closed R RnM (0 : RnM) j.+1%:R).
  have hjle A : (nuj A <= W A)%E.
    apply: le_trans (hle _) _; apply: (measure_mono hWm).
    by move=> z [].
  have hjout : nuj (~` cball j.+1) = 0%E.
    by rewrite /nuj /measure_restrict setICr (measure_empty hnm).
  have [g [_ hint hae]] := allard_weight_derivative hjm hjb hjle hjout.
  exists g; split; first exact: hint.1.
  apply: (measure_almost_everywhere_mono hWm _ hae)=> x hx hjx.
  apply: allard_radius_cvg=> e he.
  have [d [hd hdr]] := hx e he.
  exists (Num.min d 1); split; first by rewrite lt_min hd ltr01.
  move=> r /andP [hr hrm]; move: hrm; rewrite lt_min=> /andP [hrd hr1].
  have hsub : cb x r `<=` cball j.+1 := allard_closed_ball_inside hjx (ltW hr1).
  have heq : nuj (cb x r) = nu (cb x r).
    by rewrite /nuj /measure_restrict setIidr.
  rewrite /q -heq; apply: hdr; by rewrite hr hrd.
have [G hG] := choice hj.
have hP := measure_almost_everywhere_countable hWm (D := [set: nat])
  (P := fun j => [set x | cball j x -> q x r @[r --> 0^'+] --> G j x])
  (countableP _) (fun j _ => (hG j).2).
have hbound x : cball (Num.bound (mdist (0 : RnM) x)) x.
  exact/ltW/(archi_boundP (mdist_ge0 _ _)).
split.
  apply: (measure_almost_everywhere_mono hWm _ hP)=> x hx.
  exact: cvgP (hx _ I (hbound x)).
apply: (measurable_partial_real_embedding hWm).
pose f (j : nat) (x : RnM) : real_line_metric R :=
  if pselect (cball j x) then G j x else 0.
apply: (@measurable_total_functions_almost_limit R RnM (real_line_metric R) W
  hWm f _ _ _ hP).
  move=> j; apply: (measurable_total_piecewise hWm).
  - by have [_ _ _ hjm] := allard_ball_measure_facts j.
  - have hGj := real_total_measurability_projection hWm (hG j).1; exact: hGj.
  - exact: measurable_total_constant.
move=> x hx; apply: cvg_near_cst.
exists (Num.bound (mdist (0 : RnM) x))=> // j /= hmj.
have hjx : cball j x.
  apply: le_trans (hbound x) _; by rewrite ler_nat.
rewrite /f; case: (pselect (cball j x))=> [_|hn] /=; last by exfalso;
  exact: hn hjx.
by apply/esym/cvg_lim; [exact: Rhausdorff|exact: hx j I hjx].
Qed.

End WeightDerivative.
