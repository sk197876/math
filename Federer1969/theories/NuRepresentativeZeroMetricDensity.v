(** Federer (1969), 4.2.26, p. 430. The representative
    density criterion in degree zero uses the actual masses of
    the atoms of the ambient variation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology finmap.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  NormMetric InnerNorm InnerMetric NormDifferentialUP HilbertFormCompactness
  IntegralCurrentClassesUP RectifiableCurrentBasic
  CurrentSpaces CurrentIntegrationCriterion CurrentSupportGeometry
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentCompactOpenAmbientVariation AdmissibleDeformationRectifiableRestriction
  MetricDensities MetricClosedBalls PositiveRadiusLimits
  PositiveRadiusLimitBounds
  ArchimedeanReciprocal ExtendedRealBounds ExtendedRealReciprocalBounds
  MeasureUP MeasureBasic MeasureContinuityAbove MeasureFiniteUnionBound
  MeasureAlmostUP MeasureAlmostBasic BorelRegularMeasureUP RadonBorelRegularity
  HausdorffMeasure HausdorffCountingMeasure CountingMeasure TopologicalBorel
  PartialFunctionUP NuRepresentativeDefinition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_zero_metric_density_atom]: the original
    degree-zero metric density is atom mass by positive-radius
    limits in Federer 2.10.19, p. 181, and continuity from above
    in 2.1.2, p. 54. This supports 4.2.26, p. 430. *)
Lemma nu_zero_metric_density_atom (R : realType) (X : metricType R)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (hReg : is_borel_regular_measure mu) (hFinite : (mu setT < +oo)%E)
    (x : X) :
  partial_function_graph (@metric_density R X 0%N mu) x (mu [set x]).
Proof.
pose r (j : nat) := ((j.+1%:R : R)^-1).
have hr j : 0 < r j by rewrite /r invr_gt0 ltr0n.
pose F j := metric_closed_ball x (r j).
have hF j : measure_measurable mu (F j).
  exact: (borel_regular_borel_measurable hm hReg
    (closed_borel_set (@metric_closed_ball_closed R X x (r j)))).
have hMono j k : (j <= k)%N -> F k `<=` F j.
  move=> hjk y hy; apply: le_trans hy _.
  by rewrite /r lef_pV2 ?posrE ?ltr0n // ler_nat.
have hFinF : (mu (F 0%N) < +oo)%E.
  exact: le_lt_trans (measure_mono hm (subsetT (F 0%N))) hFinite.
have hInter : (\bigcap_j F j) = [set x].
  apply/seteqP; split=> y.
  - move=> hy; have [hEq|hNe] := eqVneq x y; first exact: esym hEq.
    have hPos : 0 < mdist x y by rewrite mdist_gt0.
    have [j hj] := real_reciprocal_below hPos.
    have hB := le_lt_trans (hy j I) hj.
    by move: hB; rewrite ltxx.
  move=> -> j _; change (is_true (mdist x x <= r j)).
  by rewrite mdistxx; exact: ltW (hr j).
have hLimit := measure_continuity_above hm hF hMono hFinF.
rewrite hInter in hLimit.
pose a := fine (mu [set x]).
have eA : mu [set x] = a%:E.
  rewrite /a fineK // (ge0_fin_numE (measure_nonnegative hm [set x])).
  exact: le_lt_trans (measure_mono hm (subsetT [set x])) hFinite.
have hUpper : (upper_metric_density 0%N mu x <= mu [set x])%E.
  rewrite eA; apply: extended_real_reciprocal_upper_bound => j.
  have hlt : (mu [set x] < (a + r j)%:E)%E.
    by rewrite eA lte_fin ltrDl.
  have [k hk] := hLimit.2.2 _ hlt.
  have hSmall := hk k (leqnn k).
  apply: (@positive_radius_upper_eventual_bound R _
    (a + r j)%:E (r k) (hr k)) => t /andP [_ ht].
  rewrite metric_ball_density_zero_degree.
  apply: le_trans _ (ltW hSmall).
  apply: (@measure_mono R X mu hm (metric_closed_ball x t) (F k)).
  move=> y hy; exact: le_trans hy (ltW ht).
have hLower : (mu [set x] <= lower_metric_density 0%N mu x)%E.
  apply: le_trans _ (@positive_radius_lower_ge_level R
    (metric_ball_density 0%N mu x) 1 (ltr01)).
  apply: extended_real_inf_greatest => b [t [/andP [ht _] ->]].
  rewrite metric_ball_density_zero_degree.
  apply: (@measure_mono R X mu hm [set x] (metric_closed_ball x t)) => y ->.
  change (is_true (mdist x x <= t)); by rewrite mdistxx; exact: ltW ht.
have hOrder := metric_densities_ordered 0%N mu x.
apply/metric_density_graph; split; apply/eqP; rewrite eq_le.
- by rewrite hUpper (le_trans hLower hOrder).
by rewrite hLower (le_trans hOrder hUpper).
Qed.

(** Source for [nu_representative_zero_density_iff]:
    the actual 0-density criterion of Federer 4.2.26, p. 430.
    Counting measure has no nonempty null sets. *)
Theorem nu_representative_zero_density_iff (R : realType)
    (h2 : (1 + 1 : R) != 0) n (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (nu : nat) (hnu : (0 < nu)%N)
    (T : @current_space R h2 n U hU 0%N)
    (hT : @is_integration_representable_current R h2 n 0%N U hU T) :
  let XT := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let H := @hausdorff_measure R (inner_metric_space
    (@euclidean_inner_productP R n)) 0%N in
  let G := @CurrentOpenAmbientVariation.value R h2 n 0%N U hU T hT in
  @is_rectifiable_current R h2 n U hU 0%N T ->
  (@nu_representative R h2 n U hU nu 0%N T <->
   measure_almost_everywhere_on H U [set x | exists t : \bar R,
     partial_function_graph (@metric_density R XT 0%N G) x t /\
     (t <= ((nu%:R / 2)%R)%:E)%E]).
Proof.
move=> XT H G hRect.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
pose X := R_n R n.
pose c := (nu%:R / 2 : R).
have hc : 0 < c by rewrite /c divr_gt0 ?ltr0n.
have hH := @hausdorff_measure_is_measure R IT 0%N.
have hG := @current_open_ambient_variation_measure R h2 n 0%N U hU T hT.
have hComp := rectifiable_current_compact_support hRect.
have hReg := radon_borel_regular hG
  (@current_compact_open_ambient_variation_radon R h2 n 0%N U hU T hT hComp).
have hFinite : (G setT < +oo)%E.
  have [K hK] := hRect.
  rewrite /G current_open_ambient_variation_total.
  exact: rectifiable_current_finite_mass hK.
have hAtom := @nu_zero_metric_density_atom R XT G hG hReg hFinite.
pose P := [set x | exists t : \bar R,
  partial_function_graph (@metric_density R XT 0%N G) x t /\ (t <= c%:E)%E].
change (@nu_representative R h2 n U hU nu 0%N T <->
  measure_almost_everywhere_on H U P).
split.
- move=> hRep; apply/(measure_almost_everywhere_on_implication H U P).
  apply: (measure_almost_everywhere_mono hH _
    (measure_almost_everywhere_true hH)) => x _ hx.
  exists (G [set x]); split; first exact: hAtom.
  have h := @nu_representative_bound R h2 n U hU nu 0%N T hRep hT [set x].
  by rewrite (@hausdorff_zero_singleton R IT x) mule1 in h.
move=> hP.
change (H (U `\` P) = 0%E) in hP.
have hPAt x (hx : U x) : P x.
  apply: contrapT => hn.
  have hSub : [set x] `<=` U `\` P by move=> y ->; split.
  have hh := measure_mono hH hSub.
  change (is_true (H [set x] <= H (U `\` P))%E) in hh.
  have e : H [set x] = 1%E := @hausdorff_zero_singleton R IT x.
  by move: hh; rewrite hP e lee_fin ler10.
have hBound x (hx : U x) : (G [set x] <= c%:E)%E.
  have [t [ht hle]] := @hPAt x hx.
  by move: hle; rewrite -(partial_function_single_valued (hAtom x) ht).
apply/(@nu_representative_domain R h2 n U hU nu 0%N T).
split; first exact hRect.
exists hT => A hAU.
change (G A <= c%:E * H A)%E.
have hCount : H A = @counting_measure R X A :=
  @hausdorff_zero_counting_measure R IT A.
rewrite hCount.
have [hF|hF] := pselect (finite_set A); last first.
  by rewrite (@counting_measure_infinite R X A hF)
    gt0_muley ?lte_fin // leey.
have [F hAF] := (@finite_fsetP X A).1 hF.
have hA : A = \bigcup_(j : F) [set val j].
  rewrite hAF; apply/seteqP; split=> x.
  - move=> hx; exists ([` hx]%fset); by [].
  by move=> [j _ ->]; exact: valP j.
have hS := @measure_finite_union_bound R X [the finType of (F : Type)]
  G (fun j : F => [set val j]) hG.
rewrite -hA in hS.
have eCount : @counting_measure R X A = (#|` F|%:R : R)%:E.
  by rewrite hAF counting_measure_finite.
rewrite eCount; apply: le_trans hS _.
apply: le_trans (_ : (\sum_(i : F) c%:E <= _)%E); last first.
  have e : (\sum_(i : F) c%:E) = (c * (#|` F|%:R))%:E.
    by rewrite sumEFin sumr_const cardT -cardE -cardfE mulr_natr.
  by rewrite e EFinM.
apply: lee_sum => j _; apply: hBound; apply: hAU.
by rewrite hAF; exact: valP j.
Qed.
