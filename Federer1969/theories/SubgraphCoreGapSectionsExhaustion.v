(** Federer (1969), 4.5.9 (14) and (15), p. 493. Compact base
    exhaustion extends the scalar section formula for finite-variation
    Borel indicators to each Borel test set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  InnerOwnNormTopology GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness MetricClosedBalls EuclideanNormClosedBalls
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  NormalTopCoefficient SubgraphSmoothingBoundaryVariation
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  TopologicalBorel RadonMeasureUP RadonBorelRegularity
  MeasureUP MeasureBasic MeasureContinuityBelow
  MeasureIntegralUP PartialFunctionBasic LebesgueScalarMeasure
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum
  TotalIncreasingIntegralSupremum
  SubgraphCurrentHead SubgraphCurrentBorel SubgraphCurrentMeanBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreGapSectionsExhaustion.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hP).
Local Notation EZ := (real_norm_metric_space (inner_norm_real_norm hP)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation rep := (@is_integration_representable_current R h2 n d setT hV).
Local Notation H := (@hausdorff_measure R X d).
Local Notation hH := (@hausdorff_measure_is_measure R X d).
Local Notation Leb := (@lebesgue_scalar_measure R).

Variables (T : C) (f : X -> R).
Hypothesis hB : rep (bd T).
Local Notation var :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB).
Local Notation lam := (subgraph_current_lower f).
Local Notation upper := (subgraph_current_upper f).
Local Notation phase s := [set x : X |
  (lam x <= s%:E)%E /\ (s%:E <= upper x)%E].
Local Notation prof A := (fun s : R => H (A `&` phase s)).

(** Source for [subgraph_core_gap_sections_exhaustion]: extension
    of the Borel-indicator section formula of Federer 4.5.9 (14),
    p. 493, to the full Borel tests of (15), by monotone convergence. *)
Lemma subgraph_core_gap_sections_exhaustion (W : set EZ) : borel_set W ->
  (forall A : set EZ, borel_set A -> A `<=` W -> (var A < +oo)%E ->
    is_measure_integral Leb (partial_function_total (prof A)) (var A)) ->
  is_measure_integral Leb (partial_function_total (prof W)) (var W).
Proof.
move=> hW h14.
have hMu := @current_open_ambient_variation_measure R h2 n d setT hV
  (bd T) hB.
have hRad := @subgraph_base_variation_radon R h2 n d (bd T) hB.
pose K (k : nat) := @metric_closed_ball R EZ 0 (k.+1%:R).
pose A (k : nat) := W `&` K k.
have hK k := @euclidean_norm_closed_ball_compact R n 0 (k.+1%:R).
have hAB k : borel_set (A k).
  apply: subgraph_current_borel_intersection hW _.
  exact: (closed_borel_set (compact_closed (radon_hausdorff hRad) (hK k))).
have hAI k : A k `<=` W by move=> x [].
have hAK k : A k `<=` K k by move=> x [].
have hAF k : (var (A k) < +oo)%E.
  exact: le_lt_trans (measure_mono hMu (hAK k))
    (radon_compact_finite hRad (hK k)).
have hAm i j : (i <= j)%N -> A i `<=` A j.
  move=> hij x [hx hxK]; split=> //.
  apply: le_trans hxK _; by rewrite ler_nat.
have eA : (\bigcup_k A k) = W.
  apply/seteqP; split=> x; first by move=> [k _ [hx _]].
  move=> hx; pose k := Num.bound (mdist (0 : EZ) x).
  have hxK : K k x.
    apply: le_trans (ltW (archi_boundP (mdist_ge0 (0 : EZ) x))) _.
    by rewrite ler_nat leqnSn.
  by exists k; last split.
have hWlim := @measure_continuity_below R EZ var hMu A
  (fun k => borel_regular_borel_measurable hMu
    (radon_borel_regular hMu hRad) (hAB k)) hAm.
rewrite eA in hWlim.
have hPhase s : @borel_set X (phase s).
  have e : phase s = (~` [set x : X | (s%:E < lam x)%E]) `&`
      (~` [set x : X | (upper x < s%:E)%E]).
    apply/seteqP; split=> x [h1 h2']; split=> /=.
    - by move=> hn; move: h1; rewrite leNgt hn.
    - by move=> hn; move: h2'; rewrite leNgt hn.
    - rewrite leNgt; exact/negP.
    rewrite leNgt; exact/negP.
  rewrite e; apply: subgraph_current_borel_intersection;
    apply: borel_set_complement.
  - exact: subgraph_current_lower_superlevel_borel.
  exact: subgraph_current_upper_sublevel_borel.
have hLim s : extended_increases_to (fun k => prof (A k) s) (prof W s).
  pose B k := A k `&` phase s.
  have hBM k : measure_measurable H (B k).
    apply: (borel_regular_borel_measurable hH
      (@hausdorff_measure_borel_regular R X d)).
    apply: (subgraph_current_borel_intersection _ (hPhase s)).
    exact: (inner_own_norm_borel_iff hP (A k)).2 (hAB k).
  have hBmono i j : (i <= j)%N -> B i `<=` B j.
    by move=> hij x [hx hxs]; split=> //; exact: hAm i j hij x hx.
  have eB : (\bigcup_k B k) = W `&` phase s.
    apply/seteqP; split=> x.
    - by move=> [k _ [[hx _] hxs]].
    move=> [hx hxs]; rewrite -eA in hx; have [k _ hk] := hx.
    by exists k; last split.
  by have h := @measure_continuity_below R X H hH B hBM hBmono; rewrite eB in h.
apply: (@total_increasing_integral_supremum R R Leb
  (lebesgue_scalar_is_measure R) (fun k => prof (A k)) (prof W)
  (fun k => var (A k)) (var W)).
- by move=> k s; exact: measure_nonnegative hH _.
- exact: hLim.
- move=> k; exact: (@h14 (A k) (hAB k) (hAI k) (hAF k)).
exact: extended_increasing_limit_supremum hWlim.
Qed.

End SubgraphCoreGapSectionsExhaustion.
