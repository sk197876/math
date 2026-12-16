(** Kolasiński, Lemma 9.3. Apply Federer 3.2.19 on the open
    projected balls of the carrier exhaustion. The open restriction
    preserves the approximate tangent at each point of the cut. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm HilbertFormCompactness InnerNormTopologyAdapters RealMetricBackground NormMetricScaleContinuity
  LipschitzUP MetricClosedBalls EuclideanClosedBallCompact NormDifferentialUP MeasureApproximateTangentUP
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanRectangularAdjoint
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure CountingMeasure RadonMeasureUP RadonBorelRegularity RectifiableSetUP RectifiableTangentPlaneUP
  RectifiableDensityTangent RestrictedApproximateTangent AdmissibleDeformationRectifiableLocal MeasureRectifiableSubset.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonSheetCarrier ComparisonSheetTangent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSheetCarrierTangents.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation HK := (@hausdorff_measure R (X n) k).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation projection := (fun z : X n => (p z : X k)).
Variables (A : set (X k)) (D : J -> set (X k)) (u : J -> X k -> X l) (Lip : R).
Local Notation chart t := (fun x : X k => (j x+i (u t x):X n)).
Local Notation carrier := (\bigcup_t (chart t @` D t)).
Local Notation count := (@counting_measure R J).
Local Notation B r := [set x : X k | mdist (0 : X k) x < r].
Local Notation O r := (projection @^-1` B r).
Local Notation cut r := (carrier `&` O r).
Local Notation tangent C z := (measure_approximate_tangent_cone (inner_norm_real_norm (IP n)) (measure_restrict HK C) k z).

Local Lemma continuous_base_projection : mk2_8_2_projections T p q -> continuous projection.
Proof.
move=> frame.
apply: (@metric_fixed_lipschitz_continuous R (X n) (X k) projection 1 ler01)=> x y.
rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
exact: (menne_projection_contract (mk2_8_2_projections_menne frame) (x-y)).1.
Qed.

Local Lemma finite_measurable_base_ball r : measure_measurable Leb (B r) /\ (Leb (B r) < +oo)%E.
Proof.
have radon_Leb := euclidean_lebesgue_radon R k.
split.
- exact: (@radon_open_measurable R (X k) Leb radon_Leb (B r) (metric_open_ball_open (0 : X k) r)).
have included : B r `<=` metric_closed_ball (0:X k) r by move=> x hx; exact: ltW hx.
have finite := @radon_compact_finite R (X k) Leb radon_Leb (metric_closed_ball (0:X k) r)
  (@euclidean_closed_metric_ball_compact R k (0:X k) r).
exact: le_lt_trans (@measure_mono R (X k) Leb (euclidean_lebesgue_is_measure _ _) _ _ included) finite.
Qed.

Local Lemma open_cut_tangent r z :
  mk2_8_2_projections T p q -> O r z -> tangent (cut r) z = tangent carrier z.
Proof.
move=> frame inside.
have continuous_p := continuous_base_projection frame.
have open_O := @open_comp (X n) (X k) projection (B r)
  (fun w _ => continuous_p w) (metric_open_ball_open (0:X k) r).
have local := @approximate_tangent_cone_open_restrict R (E n) (inner_norm (IP n))
  (inner_norm_real_norm (IP n)) (measure_restrict HK carrier) k (O r) z
  ((inner_norm_openP (IP n) (O r)).1 open_O) inside.
by rewrite measure_restrict_intersection in local.
Qed.

Theorem mk2_9_3_local_carrier_tangent_planes :
  mk2_8_2_projections T p q -> measure_measurable Leb A ->
  (forall t, D t `<=` A /\ measure_measurable Leb (D t)) ->
  (forall t, is_metric_lipschitz_bound setT (u t) Lip) ->
  (forall x, A x -> count [set t | D t x] = Q%:R%:E) ->
  measure_almost_everywhere_on HK carrier
    (is_m_dimensional_approximate_tangent k (measure_restrict HK carrier)).
Proof.
move=> frame measured_A domains lips multiplicity.
have measure_H := @hausdorff_measure_is_measure R (X n) k.
have [_ _ cuts] := @mk2_9_3_carrier_measurable_and_rectifiable R k l Q J T p q A D u Lip
  frame measured_A domains lips multiplicity.
pose regular C := is_m_dimensional_approximate_tangent k (measure_restrict HK C).
have good_cut r : measure_almost_everywhere_on HK (cut r) (regular (cut r)).
  have [measured_B finite_B] := finite_measurable_base_ball r.
  have [measured rect] := cuts (B r) measured_B finite_B.
  have [almost _] := @federer_3_2_19 R k n (cut r) rect measured.
  apply: (measure_null_subset measure_H _ almost)=> z [belongs no_plane].
  by split=> // hz; exact: no_plane hz.2.
have tangent_local r z : O r z -> regular (cut r) z -> regular carrier z.
  move=> inside [S plane].
  by exists S; rewrite -(open_cut_tangent frame inside); exact plane.
pose exceptional (m : nat) := cut (m%:R) `\` regular (cut (m%:R)).
have null := @measure_null_countable_union R (X n) nat HK measure_H setT exceptional (countableP _)
  (fun m _ => good_cut (m%:R)).
apply: (measure_null_subset measure_H _ null)=> z [in_carrier no_plane].
pose m := Num.bound (mdist (0:X k) (projection z)).
have within : O (m%:R) z.
  apply: archi_boundP; exact: mdist_ge0.
exists m=> //; split; first exact (conj in_carrier within).
by move=> h; exact: no_plane (@tangent_local (m%:R) z within h).
Qed.

Theorem mk2_9_3_local_carrier_rectifiable (K : set (X n)) :
  mk2_8_2_projections T p q -> measure_measurable Leb A ->
  (forall t, D t `<=` A /\ measure_measurable Leb (D t)) ->
  (forall t, is_metric_lipschitz_bound setT (u t) Lip) ->
  (forall x, A x -> count [set t | D t x] = Q%:R%:E) -> compact K ->
  is_measure_m_rectifiable HK k (carrier `&` K).
Proof.
move=> frame measured_A domains lips multiplicity compact_K.
have measure_Leb := euclidean_lebesgue_is_measure R k.
have radon_Leb := euclidean_lebesgue_radon R k.
have [_ _ cuts] := @mk2_9_3_carrier_measurable_and_rectifiable R k l Q J T p q A D u Lip
  frame measured_A domains lips multiplicity.
have continuous_p := continuous_base_projection frame.
have compact_B := continuous_compact (continuous_subspaceT continuous_p) compact_K.
have [_ rect] := cuts (projection @` K) (radon_compact_measurable measure_Leb radon_Leb compact_B)
  (radon_compact_finite radon_Leb compact_B).
apply: measure_rectifiable_subset _ rect=> z [Cz Kz].
by split; first exact Cz; exists z.
Qed.

Theorem mk2_9_3_local_carrier_tangent_of_sheet t :
  mk2_8_2_projections T p q -> measure_measurable Leb A ->
  (forall a, D a `<=` A /\ measure_measurable Leb (D a)) ->
  (forall a, is_metric_lipschitz_bound setT (u a) Lip) ->
  (forall x, A x -> count [set a | D a x] = Q%:R%:E) ->
  measure_almost_everywhere_on Leb (D t) [set x | exists F : Hom (E k) (E l),
    has_norm_differential (inner_norm (IP k)) (inner_norm (IP l)) setT (u t) x F /\
    tangent carrier (chart t x) = range (j+hom_comp i F)].
Proof.
move=> frame measured_A domains lips multiplicity.
have measure_Leb := euclidean_lebesgue_is_measure R k.
have [_ _ cuts] := @mk2_9_3_carrier_measurable_and_rectifiable R k l Q J T p q A D u Lip
  frame measured_A domains lips multiplicity.
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have base x : projection (chart t x) = x.
  by rewrite /= (linD (hom_linear p)) pj pi0 addr0.
pose good C := [set x | exists F : Hom (E k) (E l),
    has_norm_differential (inner_norm (IP k)) (inner_norm (IP l)) setT (u t) x F /\
    tangent C (chart t x) = range (j+hom_comp i F)].
have almost_cut r : measure_almost_everywhere_on Leb (D t `&` B r) (good (cut r)).
  have [measured_B finite_B] := finite_measurable_base_ball r.
  have [measured_cut rect_cut] := cuts (B r) measured_B finite_B.
  have measured_domain := measure_measurable_intersection measure_Leb (domains t).2 measured_B.
  have included : chart t @` (D t `&` B r) `<=` cut r.
    move=> z [x [Dx Bx] <-]; split; first by exists t=> //; exists x.
    change (is_true (mdist (0:X k) (p (chart t x)) < r)).
    by rewrite (base x).
  exact: (@mk2_9_3_comparison_tangent_of_sheet R k l T p q (cut r) (D t `&` B r) (u t) Lip
    frame (lips t) measured_domain measured_cut rect_cut.2 included).
pose exceptional (m : nat) := (D t `&` B (m%:R)) `\` good (cut (m%:R)).
have null := @measure_null_countable_union R (X k) nat Leb measure_Leb setT exceptional (countableP _)
  (fun m _ => almost_cut (m%:R)).
apply: (measure_null_subset measure_Leb _ null)=> x [Dx missing].
pose m := Num.bound (mdist (0:X k) x).
have Bx : B (m%:R) x by apply: archi_boundP; exact: mdist_ge0.
exists m=> //; split; first exact (conj Dx Bx).
move=> [F [diff graph]].
apply: missing; exists F; split=> //.
have Oc : O (m%:R) (chart t x).
  change (is_true (mdist (0:X k) (p (chart t x)) < m%:R)).
  by rewrite (base x).
by rewrite -(open_cut_tangent frame Oc).
Qed.

End ComparisonSheetCarrierTangents.
