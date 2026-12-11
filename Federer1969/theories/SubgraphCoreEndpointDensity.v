(** Federer (1969), 4.5.9(5), p. 492. The projection of the two
    finite endpoint graphs inside an open set has upper density at
    least one half at every point outside the exceptional jump set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric HilbertFormCompactness
  EuclideanBlockCoordinates
  EuclideanOneCoordinate EuclideanOneNormDifferential NormalTopSlab
  EuclideanLebesgueDimensions EuclideanClosedBallVolume
  EuclideanNoncenteredVitali
  EuclideanLebesgueDensity MetricClosedBalls MetricDensities
  EuclideanMetricZeroDensity MetricDensityZero MeasureRestriction
  MeasureUP MeasureAlmostUP MeasureSetDensity PartialFunctionUP
  CenteredBallRelations CenteredNullSetDensity EuclideanZeroDensityUnion
  MeasurableFunctionUP SummableRealFunctionUP ExtendedRealOrderTopology
  SubgraphCurrentHead SubgraphGraphMap SubgraphCoreDensityThreshold
  SubgraphCoreApproximateOrder SubgraphCoreEndpointProjectionSet
  SubgraphCoreEndpointNeighbourhood SubgraphCoreEndpointNegligibleRemoval
  GaussGreenExteriorNormal GaussGreenHalfBallPhaseDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreEndpointDensity.
Variable R : realType.
Variable j : nat.
Local Notation n := j.+1.
Local Notation H d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (H (n+1))).
Local Notation Z := (inner_metric_space (H n)).
Local Notation ZN d := (real_norm_metric_space (inner_norm_real_norm (H d))).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation B := (@metric_closed_ball R [the metricType R of Z]).
Local Notation p := (@normal_top_projection R n).
Local Notation h := (@normal_top_height R n).
Local Notation g := (@subgraph_graph_map R n).
Local Notation split_blocks := (@euclidean_block_split R n 1).
Variable f : R_n R n -> R.
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation E := (subgraph_current_jump f).
Local Notation D := (@subgraph_core_endpoint_set R n f).
Local Notation Q s := ([set x : Z | s <= f x]).
Local Notation good := [set x : Z | lo x = (f x)%:E /\ hi x = (f x)%:E].
Local Notation zero_at W a := (partial_function_graph
  (measure_set_density L (@centered_closed_ball_relation R
    [the metricType R of Z]) W) a 0%E).
Local Notation upper_density W a :=
  (upper_metric_density n (measure_restrict L W) a).

(** Source for [subgraph_core_endpoint_projected_upper_density]: the
    upper density estimate for P on p. 492. At an endpoint over a
    jump, a nearby level between the approximate heights supplies
    the relevant half-volume. Away from the jump, the full ball
    suffices. The common negligible set records the failure of both
    approximate heights to equal the height almost everywhere. *)
Theorem subgraph_core_endpoint_projected_upper_density (U : set X)
    (N : set Z) :
  is_measure_measurable_function L (real_total_integrand f) ->
  @open (ZN (n+1)) U -> N `<=` E ->
  (forall b, (E `\` N) b -> exists u : Z,
    forall s : R, (lo b < s%:E < hi b)%E ->
      @is_gauss_green_exterior_normal R n (Q s) b u) ->
  forall b, ((p @` (D `&` U)) `\` N) b ->
    ((1/2:R)%:E <= upper_density ((p @` (D `&` U)) `\` N) b)%E.
Proof.
move=> hF hU hN hNormals b [[y [hD hy] hp] hbN].
pose P := (p @` (D `&` U)) `\` N.
pose J := ~` good.
have hJ : L J = 0%E :=
  @subgraph_core_approximate_heights_almost_value R n f hF.
have hBalls (z : Z) r : 0 < r ->
    (0 < L (B z r))%E /\ L (B z r) \is a fin_num.
  move=> hr; split; first exact (@euclidean_closed_ball_positive R n z r hr).
  by rewrite euclidean_closed_ball_normalized_volume ?ltW // fin_numE.
have hJ0 : zero_at J b := @centered_null_set_density_zero R
  [the metricType R of Z] L J b hm hBalls hJ.
have [d [e [[hd he] hIn]]] :=
  @subgraph_core_endpoint_product_neighbourhood R n U y hU hy.
have eCoord : (split_blocks y).2 ord0 = h y.
  by rewrite normal_top_height_value /euclidean_block_split /= ffunE.
pose l := h y - e.
pose r := h y + e.
have hl : l < h y by rewrite /l; lra.
have hr : h y < r by rewrite /r; lra.
have hWindow x : B b d x -> l <= f x <= r -> good x -> P x.
  move=> hx /andP [hxLo hxHi] [hXLo hXHi].
  have hGraph : U (g f x).
    apply: (hIn x (@euclidean_one_embed R (f x))).
    - change (is_true (inner_norm (H n) (p y - x) <= d)).
      by rewrite hp.
    change (is_true (inner_norm (H 1)
      ((split_blocks y).2 - euclidean_one_embed (f x)) <= e)).
    rewrite euclidean_one_norm_coordinate ffunE eCoord
      /euclidean_one_embed !ffunE -[h y - f x]opprB normrN ler_norml.
    apply/andP; split.
    - by rewrite lerBrDr addrC.
    by rewrite lerBlDr addrC.
  split.
  - exists (g f x); last exact: subgraph_graph_projection.
    split; last exact hGraph.
    left; by rewrite subgraph_graph_height subgraph_graph_projection hXLo.
  move=> hxN; have hxE := hN _ hxN.
  by move: hxE; rewrite /subgraph_current_jump /= hXLo hXHi ltxx.
have hTransfer (A W : set Z) :
    (forall x, A x -> ~ W x -> l <= f x <= r) ->
    zero_at W b -> ((1/2:R)%:E <= upper_density A b)%E ->
    ((1/2:R)%:E <= upper_density P b)%E.
  move=> hBand hW hHalf.
  have hCover : A `&` B b d `<=` P `|` (J `|` W).
    move=> x [hx hxB].
    case: (pselect (J x))=> hxJ; first by right; left.
    case: (pselect (W x))=> hxW; first by right; right.
    left; apply: hWindow hxB (hBand x hx hxW) _; exact: contrapT hxJ.
  have hUnion := euclidean_zero_density_union hJ0 hW.
  have hZero := euclidean_relative_zero_metric_zero_density hUnion.
  have [hUpper _] := hZero.
  apply: le_trans hHalf _.
  exact: (@subgraph_core_endpoint_upper_density_removal R
    [the metricType R of Z] n L A P (J `|` W) b d hm hd hCover hUpper).
case: (pselect (E b))=> hbE; last first.
- have hOrder := @subgraph_core_approximate_heights_ordered R n f b.
  have hRev : (hi b <= lo b)%E by rewrite leNgt; apply/negP.
  have hEq : lo b = hi b by apply/le_anti/andP.
  have hHeight : lo b = (h y)%:E.
    case: hD=> eHeight; rewrite hp in eHeight; first exact: esym eHeight.
    by rewrite hEq.
  have hLess : (l%:E < lo b)%E by rewrite hHeight lte_fin.
  have hMore : (hi b < r%:E)%E by rewrite -hEq hHeight lte_fin.
  have hLeft := @subgraph_core_lower_threshold_density R n f b l hLess.
  have hRight := @subgraph_core_upper_threshold_density R n f b r hMore.
  apply: (hTransfer setT
    ([set x : Z | f x < l] `|` [set x : Z | r < f x]))
    _ (euclidean_zero_density_union hLeft hRight) _.
  - move=> x _ hx; apply/andP; split; rewrite leNgt; apply/negP=> hBad.
    + by apply: hx; left.
    by apply: hx; right.
  have hFull : measure_restrict L setT = L
    by apply: funext=> K; rewrite /measure_restrict setTI.
  rewrite hFull (euclidean_lebesgue_upper_lower_density b).1.
  change (is_true ((1/2:R)%:E <= (1:R)%:E)%E).
  rewrite lee_fin; lra.
have [u hu] := hNormals b (conj hbE hbN).
case: hD => eHeight; rewrite hp in eHeight.
- have hlt : ((h y)%:E < hi b)%E by rewrite eHeight.
  have [q [hq hQ]] := @extended_rationals_order_dense R _ _ hlt.
  have hq' : h y < (ratr q : R) by move: hq; rewrite lte_fin.
  pose s := Num.min (ratr q : R) r.
  have hS1 : h y < s by rewrite /s lt_min hq' hr.
  have hSR : s <= r by rewrite /s ge_min lexx orbT.
  have hSQ : s <= ratr q by rewrite /s ge_min lexx.
  have hS2 : (s%:E < hi b)%E.
    apply: le_lt_trans _ hQ; by rewrite lee_fin.
  have hS : (lo b < s%:E < hi b)%E
    by apply/andP; split=> //; rewrite -eHeight lte_fin.
  have hLess : (l%:E < lo b)%E by rewrite -eHeight lte_fin.
  have hLeft := @subgraph_core_lower_threshold_density R n f b l hLess.
  have hLowHalf := @gauss_green_phase_half_density_lower_bound R j
    (~` Q s) b (-u) (gauss_green_exterior_normal_complement (hu s hS)).
  apply: (hTransfer (~` Q s) [set x : Z | f x < l] _ hLeft hLowHalf).
  move=> x hx hBad; apply/andP; split.
  - by rewrite leNgt; apply/negP.
  apply: le_trans _ hSR; rewrite leNgt; apply/negP=> hRev.
  exact: hx (ltW hRev).
have hlt : (lo b < (h y)%:E)%E by rewrite eHeight.
have [q [hq hQ]] := @extended_rationals_order_dense R _ _ hlt.
have hQ' : (ratr q : R) < h y by move: hQ; rewrite lte_fin.
pose s := Num.max (ratr q : R) l.
have hS1 : s < h y by rewrite /s gt_max hQ' hl.
have hQL : l <= s by rewrite /s le_max lexx orbT.
have hSQ : ratr q <= s by rewrite /s le_max lexx.
have hS2 : (lo b < s%:E)%E.
  apply: lt_le_trans hq _; by rewrite lee_fin.
have hS : (lo b < s%:E < hi b)%E
    by apply/andP; split=> //; rewrite -eHeight lte_fin.
have hMore : (hi b < r%:E)%E by rewrite -eHeight lte_fin.
have hRight := @subgraph_core_upper_threshold_density R n f b r hMore.
have hHighHalf := @gauss_green_phase_half_density_lower_bound R j
    (Q s) b u (hu s hS).
apply: (hTransfer (Q s) [set x : Z | r < f x] _ hRight hHighHalf).
move=> x hx hBad; apply/andP; split; first exact: le_trans hQL hx.
by rewrite leNgt; apply/negP.
Qed.
End SubgraphCoreEndpointDensity.
