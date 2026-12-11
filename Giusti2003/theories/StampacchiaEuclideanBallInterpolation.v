(** Giusti (2003), section 10.4, application of Theorem 2.14.
    Choose the radial change of coordinates for the Euclidean
    ball in the interpolation argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  EuclideanBallVolume EuclideanClosedBallVolume InnerNorm RealNormUP NormMetric VectorDaniellHypotheses CompleteMetricUP
  SeparableTargetNormedMeasurability CoveringFamilyUP MetricClosedBalls LipschitzUP BorelRegularMeasureUP
  TopologicalBorel MeasureUP MeasureSplit MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  CountablyMeasurableUP CountablyMeasurableBasic
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasurableNormedFunctionUP
  RestrictedFunctionMeasurability RestrictedTotalLone TotalScalarCutoff
  RadialHolderExtensionPolar RealPower RealPowerNaturalHausdorff.
From Giusti2003 Require Import CalderonZygmundCubes JohnNirenbergCubes JohnNirenbergCellMeans JohnNirenbergMeanField
  StampacchiaCubeMeans StampacchiaHighEndpoint StampacchiaFiniteMeasureInclusion.
From Giusti2003 Require Import StampacchiaBallCubeMap.
From Giusti2003 Require Import StampacchiaBallInterpolation.
From Giusti2003 Require Import MarcinkiewiczLevelSplit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StampacchiaEuclideanBallInterpolation.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation corner := ([ffun _ : 'I_m => (-1:R)] : X).
Local Notation Root := (@giusti_calderon_zygmund_domain R m corner 2).
Local Notation S := (@giusti_jn_cube R m Root).
Local Notation mass s := (@giusti_jn_cube_mass R m Root s).
Local Notation openBall := (@metric_open_ball R E ((0:X):E) (1:R)).
Local Notation ball := (@metric_closed_ball R E ((0:X):E) (1:R)).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hmu W := (measure_restrict_is_measure hm W).
Local Notation I gamma f b := (is_measure_integral gamma (real_total_integrand f) b%:E).

Variables (V W : lmodType R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Local Notation WT := (real_norm_metric_space hNW).
Hypotheses (hSep : is_separable_normed_space hNW) (hComplete : is_complete_metric_space WT).
Local Notation Meas nu f := (is_measure_measurable_function nu (partial_function_total (f : E -> WT))).
Local Notation InP u p b := (I (mu ball) (fun x => real_power (NV (u x)) p) b).
Local Notation OutP nu v p b := (I nu (fun x => real_power (NW (v x)) p) b).
Local Notation Ltwo u := (exists b, InP u 2 b).
Section AdmissibleInputs.
Variable admissible : (E -> V) -> Prop.
Hypothesis hTruncate : forall u a, admissible u ->
  admissible (giusti_marcinkiewicz_upper NV u a) /\
  admissible (giusti_marcinkiewicz_lower NV u a).
Local Notation dom u := (admissible u /\ Ltwo u).
Local Notation cut := (@giusti_jn_vector_cutoff R E W Root).
Variable T : (E -> V) -> E -> W.
Hypotheses (hLinear : forall u v, dom u -> dom v ->
    measure_almost_everywhere (mu ball) [set x : E | T (fun y => u y+v y) x = T u x+T v x])
  (hMeas : forall u, dom u -> Meas (mu ball) (T u)).
Variables (A B : R).
Hypotheses (hA : 0 <= A) (hB : 0 <= B).
Hypothesis hTwo : forall u b, admissible u -> InP u 2 b -> exists a, OutP (mu ball) (T u) 2 a /\ a <= A^+2*b.
Hypothesis hBound : forall u M, dom u -> 0 <= M -> (forall x, NV (u x) <= M) ->
  forall (b : E) r, ball b -> 0 < r -> exists c d,
    I (mu (ball `&` metric_open_ball b r)) (fun x => (NW (T u x-c))^+2) d /\
    d <= (B*M)^+2*r^+m.
Theorem giusti_10_63_euclidean_ball_interpolation_on_domain p :
  2 < p -> exists C, 0 <= C /\ forall u b, admissible u -> InP u p b ->
    exists a, OutP (mu ball) (T u) p a /\ 0 <= a <= C*b.
Proof.
move=> hp.
have [F [G [L [K [hL [hK [hFG [hGF [hFL [hGL hBoth]]]]]]]]]] :=
  @giusti_10_63_ball_cube_lipschitz_equivalence R m.
have hL1 : 0 < L+1 by lra.
have hK1 : 0 < K+1 by lra.
have hF : @is_metric_lipschitz_bound R E E setT F (L+1).
  split; first exact (ltW hL1).
  move=> x y _ _; rewrite !inner_metric_distanceE.
  apply: le_trans (hFL x y) (@ler_wpM2r R _ (inner_norm_nonnegative hX (x-y)) _ _ _).
  by rewrite lerDl.
have hG : @is_metric_lipschitz_bound R E E setT G (K+1).
  split; first exact (ltW hK1).
  move=> x y _ _; rewrite !inner_metric_distanceE.
  apply: le_trans (hGL x y) (@ler_wpM2r R _ (inner_norm_nonnegative hX (x-y)) _ _ _).
  by rewrite lerDl.
have hMap r (hr : 0 < r) := (hBoth r hr).1.
have hMapBack x (hx : openBall x) : Root (G x).
  have hNX : NX x < 1.
    move: hx; change (is_true (mdist (0:E) x < 1) -> is_true (NX x < 1)).
    by rewrite (metric_sym (0:E) x) inner_metric_distanceE subr0.
  have h := (hBoth 1 ltr01).2 x.
  move=> i; have hi := h.2 hNX i.
  move: hi; rewrite ltr_norml=> /andP[hlo hhi].
  apply/andP; rewrite !ffunE.
  split; first exact: ltW hlo.
  have e : (-1:R)+2 = 1 by lra.
  by rewrite e.
exact: (@giusti_10_63_ball_interpolation_on_domain R m F G (L+1) (K+1)
  hFG hGF hF hG hL1 hK1 hMap hMapBack V W NV NW hNV hNW hSep hComplete
  admissible hTruncate T hLinear hMeas A B hA hB hTwo hBound p hp).
Qed.
End AdmissibleInputs.

Variable T : (E -> V) -> E -> W.
Hypotheses (hLinear : forall u v, Ltwo u -> Ltwo v ->
    measure_almost_everywhere (mu ball) [set x : E | T (fun y => u y+v y) x = T u x+T v x])
  (hMeas : forall u, Ltwo u -> Meas (mu ball) (T u)).
Variables (A B : R).
Hypotheses (hA : 0 <= A) (hB : 0 <= B).
Hypothesis hTwo : forall u b, InP u 2 b -> exists a, OutP (mu ball) (T u) 2 a /\ a <= A^+2*b.
Hypothesis hBound : forall u M, Ltwo u -> 0 <= M -> (forall x, NV (u x) <= M) ->
  forall (b : E) r, ball b -> 0 < r -> exists c d,
    I (mu (ball `&` metric_open_ball b r)) (fun x => (NW (T u x-c))^+2) d /\
    d <= (B*M)^+2*r^+m.

Theorem giusti_10_63_euclidean_ball_interpolation p :
  2 < p -> exists C, 0 <= C /\ forall u b, InP u p b ->
    exists a, OutP (mu ball) (T u) p a /\ 0 <= a <= C*b.
Proof.
move=> hp.
have [C [hC h]] := @giusti_10_63_euclidean_ball_interpolation_on_domain
  (fun _ => True) (fun _ _ _ => conj Logic.I Logic.I) T
  (fun u v hu hv => @hLinear u v hu.2 hv.2) (fun u hu => @hMeas u hu.2)
  A B hA hB (fun u b _ => @hTwo u b) (fun u M hu => @hBound u M hu.2) p hp.
exists C; split=> // u b hb.
exact: (@h u b Logic.I hb).
Qed.
End StampacchiaEuclideanBallInterpolation.
