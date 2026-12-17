(** Federer (1969), 4.5.15, p. 511. The log-log height has
    unbounded essential range, while the combined variation
    of its top-dimensional current and boundary has the
    critical (n-1)-dimensional growth bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric CompactSupportFunctionUP EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes EuclideanBallVolume EuclideanDistributionMeasureContext
  MetricClosedBalls TopologicalBorel ExteriorGrading Hom
  CurrentSpaces CurrentCoefficientNorms EuclideanTopCurrentMass CurrentBoundary CurrentDensityUP
  CurrentIntegrationCriterion CurrentOpenDensityActionUP CurrentOpenDensityActionScale
  CurrentOpenAmbientVariationSealed NormalTopCoefficient SubgraphCurrentStatement
  MeasureUP MeasureAlmostUP MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic SummableSubsetRestriction RealSubsetIntegralGraph RealPower
  RealTotalMeasurabilityProjection TotalScalarMeasurability
  SubgraphCriticalLogProfile SubgraphCriticalRadialHeight SubgraphCriticalSupport
  SubgraphCriticalIntegrability SubgraphCriticalMassIntegrability SubgraphCriticalDensityFields
  SubgraphCriticalWeakGradient SubgraphCriticalDensityVariation SubgraphCriticalBallIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalExample.
Variables (R : realType) (h2 : (1+1 : R) != 0) (j : nat).
Local Notation n := j.+2.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation E := (inner_metric_space ip).
Local Notation EN := (real_norm_metric_space hN).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation hU := (@normal_top_base_interior R n).
Local Notation C q := (@current_space R h2 n setT hU q).
Local Notation rep q := (@is_integration_representable_current R h2 n q setT hU).
Local Notation bd := (@current_boundary R h2 n m setT hU).
Local Notation VN q := (@current_vector_mass R h2 n q).
Local Notation hVN q := (@current_vector_mass_real_norm R h2 n q).
Local Notation variation q P hP := (@CurrentOpenAmbientVariation.value R h2 n q setT hU P hP).
Local Notation f := (@subgraph_critical_height R n).
Local Notation G := (@subgraph_critical_gradient R n).
Local Notation k := (@subgraph_critical_log_radius R).
Local Notation top := (@subgraph_critical_top_vector R j).
Local Notation B := (@subgraph_critical_gradient_contraction R h2 j).
Local Notation alpha := (euclidean_unit_ball_volume R n).
Local Notation M := (fun x : X => f x + N (G x)).

Local Lemma critical_real_subset_add (A : set X) (F H : X -> R) (a b : \bar R) :
  is_measure_subset_integral mu A (real_total_integrand F) a ->
  is_measure_subset_integral mu A (real_total_integrand H) b ->
  (exists u v : R, a = u%:E /\ b = v%:E) ->
  is_measure_subset_integral mu A (real_total_integrand (fun x => F x+H x)) (a+b)%E.
Proof.
move=> ha hb [u [v [eu ev]]].
rewrite eu in ha.
rewrite ev in hb.
pose cut (g : X -> R) x := if pselect (A x) then g x else 0.
have hOn g x : A x -> cut g x = g x by move=> hx; rewrite /cut; case: pselect.
have hOff g x : ~ A x -> cut g x = 0 by move=> hx; rewrite /cut; case: pselect.
have h1 := (@real_subset_integral_total R X mu A F (cut F) u%:E (hOn F) (hOff F)).1 ha.
have h2' := (@real_subset_integral_total R X mu A H (cut H) v%:E (hOn H) (hOff H)).1 hb.
have h := @real_total_integral_add R X mu hm (cut F) (cut H) u v h1 h2'.
have e : (fun x => cut F x+cut H x) = cut (fun x=>F x+H x).
  apply: funext=> x.
  have [hx|hx] := pselect (A x).
  - by rewrite (@hOn F x hx) (@hOn H x hx) (@hOn (fun y=>F y+H y) x hx).
  - by rewrite (@hOff F x hx) (@hOff H x hx) (@hOff (fun y=>F y+H y) x hx) addr0.
rewrite e in h; rewrite eu ev -EFinD.
exact: ((@real_subset_integral_total R X mu A (fun x=>F x+H x)
  (cut (fun x=>F x+H x)) (u+v)%:E (hOn _) (hOff _)).2 h).
Qed.

(** Source for [federer_4_5_15_critical_example]: the counterexample
    at the end of Federer 4.5.15, p. 511, referred to in 4.3.11,
    p. 448. The displayed gamma uses the same mass densities as
    the ball estimate, without changing the critical exponent. *)
Theorem federer_4_5_15_critical_example :
  exists P : C n, exists hP : rep n P, exists hB : rep m (bd P), exists I : R,
    @subgraph_current_restriction R h2 n P f /\
    @real_function_support R EN f = metric_closed_ball (0 : EN) k /\
    (forall q : R, 1 <= q -> exists c : R, is_measure_integral mu
      (real_total_integrand (fun x => real_power (f x) q)) c%:E) /\
    (forall b : R, ~ measure_almost_everywhere mu [set x : X | f x <= b]) /\
    0 <= I /\ is_measure_integral mu (real_total_integrand (fun x => (M x)^+n)) I%:E /\
    forall (y : E) (r : R), 0 < r ->
      let A := metric_closed_ball y r in
      (variation n P hP A + variation m (bd P) hB A <=
        (@subgraph_critical_ball_coefficient R j I * alpha * r^+j.+1)%:E)%E.
Proof.
have [P [Q [hRes [hTop [hPositive hBoundary]]]]] :=
  @subgraph_critical_weak_gradient R h2 j.
have hF := @subgraph_critical_height_density_integrable R h2 j f
  (@subgraph_critical_height_summable R j) (@subgraph_critical_height_nonnegative R n).
have [hP hMass] := @subgraph_critical_density_variation_integral R h2 n n
  (fun x => f x*:top) P hF hTop.
have hG := @subgraph_critical_gradient_cut_density_integrable R h2 j 0 (lexx 0).
have eG : (fun x => B (if 0 < N x < k then G x else 0)) = (fun x => B (G x)).
  apply: funext=> x; rewrite /subgraph_critical_gradient.
  by case hBand : (0 < N x < k); rewrite ?hBand.
rewrite eG in hG.
have hNeg := @subgraph_critical_negated_density_integrable R h2 n m (fun x => B (G x)) hG.
have hActB := @open_current_density_scale_action R h2 n m setT hU mu hm
  (fun x => B (G x)) Q (-1) hPositive.
have eNeg : (fun x : X => (-1:R)*:B (G x)) = (fun x => -B (G x)).
  by apply: funext=> x; rewrite scaleN1r.
have eBd : (-1:R)*:Q = bd P by rewrite scaleN1r hBoundary.
rewrite eNeg eBd in hActB.
have [hB hBMass] := @subgraph_critical_density_variation_integral R h2 n m
  (fun x => -B (G x)) (bd P) hNeg hActB.
have eTop : (fun x => VN n (f x*:top)) = f.
  apply: funext=> x.
  by rewrite (real_seminorm_scale (hVN n).1) (ger0_norm (subgraph_critical_height_nonnegative x))
    /subgraph_critical_top_vector euclidean_top_current_vector_mass_one mulr1.
have eBound : (fun x => VN m (-B (G x))) = (fun x => N (G x)).
  by apply: funext=> x; rewrite (real_seminorm_negate (hVN m).1) subgraph_critical_gradient_contraction_mass.
rewrite eTop in hMass.
rewrite eBound in hBMass.
have [I [hI hPower]] := @subgraph_critical_total_density_integral R j.
exists P,hP,hB,I; split=> //.
split; first exact: subgraph_critical_height_support.
split.
  move=> q hq; have [c [_ hc]] := @subgraph_critical_height_power_integral R j q hq.
  by exists c.
split; first exact: (@subgraph_critical_height_essentially_unbounded R j.+1).
split=> //; split=> // y r hr.
pose A := metric_closed_ball y r.
change (is_true ((variation n P hP A + variation m (bd P) hB A <=
  (@subgraph_critical_ball_coefficient R j I * alpha * r^+j.+1)%:E)%E)).
have hA : measure_measurable mu A :=
  euclidean_borel_measurable (closed_borel_set (@metric_closed_ball_closed R E y r)).
have [a ha] := @subgraph_critical_height_summable R j.
have [b hb] := @subgraph_critical_gradient_summable R j.
have hM := @real_total_integral_add R X mu hm f (fun x=>N (G x)) a b ha hb.
have hMMeas := real_total_scalar_measurable hm (real_total_measurability_projection hm hM.1).
have hM0 x : 0 <= M x :=
  addr_ge0 (subgraph_critical_height_nonnegative x) (inner_norm_nonnegative ip (G x)).
have [c [hc hLe]] := @subgraph_critical_density_ball_integral R j M I hM0 hMMeas hI hPower y r hr.
have hT := hMass A hA.
have hD := hBMass A hA.
have hFiniteSubsetValue (g : X -> R) z : is_measure_summable mu (real_total_integrand g) ->
    is_measure_subset_integral mu A (real_total_integrand g) z -> exists x : R, z = x%:E.
  move=> hg hz.
  have [v hv] := @summable_measurable_zero_extension R X mu hm A _ hA hg.
  by exists v; exact: (measure_integral_unique hz hv).
have [a' ea] := hFiniteSubsetValue f _ (ex_intro _ a ha) hT.
have [b' eb] := hFiniteSubsetValue (fun x=>N (G x)) _ (ex_intro _ b hb) hD.
have hSum := critical_real_subset_add hT hD (ex_intro _ a' (ex_intro _ b' (conj ea eb))).
have e := measure_integral_unique hSum hc.
by rewrite e lee_fin.
Qed.
End SubgraphCriticalExample.
