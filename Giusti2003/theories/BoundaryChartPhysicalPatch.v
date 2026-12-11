(** Giusti (2003), section 8.5 and Theorem 10.3. The inverse
    chart gives an open physical neighbourhood with finite measure,
    and its differential coefficients are bounded and Lipschitz
    on that neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit
  EuclideanHomInnerCharts EuclideanCoordinateMetric FiniteCoordinates SphereIntegralParametric
  InnerNorm InnerMetric InnerNormedTopology InnerProductUP
  Hom HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormRegularity
  NormClassOneUP NormClassZeroComposition NormClassZeroArithmetic
  EuclideanNormClosedBalls MetricClosedBalls EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  GradientKernelConvolution CurrentMapDifferential MetricLipschitzCompactImage LipschitzUP.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BallBoundaryHalfBall BallBoundaryChartImage BallBoundaryChartCoefficient BoundaryRoundPatchMeasure
  BoundaryChartPatchRestriction BoundaryChartDifferentialLipschitz.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartPhysicalPatch.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation XY := (Hom X X).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m m).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation chart r := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation small r := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation strip r := (@giusti_8_5_ball_chart_strip R n r).
Local Notation round r := [set x : E | NX x < r].
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation U rho := (half `&` round rho).
Local Notation P r rho := (chart r @` U rho).
Local Notation D r := (@current_map_differential R m m (strip r) (chart r)).

Theorem giusti_10_3_physical_patch_geometry r rho :
  0 < r -> 0 < rho -> rho < r/2 -> small r `<=` strip r ->
  (forall x, U rho x -> norm_domain_interior NX (U rho) x) /\
  measure_measurable Leb (U rho) /\
  (forall x, P r rho x -> norm_domain_interior NX (P r rho) x) /\
  measure_measurable Leb (P r rho) /\
  U rho `<=` small r /\ P r rho `<=` small r /\ P r rho `<=` round r /\
  chart r @` (P r rho) = U rho /\
  exists mass, 0 <= mass /\
    (measure_restrict Leb (U rho)) setT=mass%:E /\
    (measure_restrict Leb (P r rho)) setT=mass%:E.
Proof.
move=> hr hRho hR hStrip.
have [hU [hUM [mass [hm0 hmE]]]] := @giusti_10_3_round_half_patch_measure R n rho hRho.
have hRound := @giusti_10_3_round_patch_measurable R n rho.
have hBound x (hx : round rho x) : `|x:E| < r/2.
  by rewrite inner_norm_topologyE; exact: lt_trans hx hR.
have [hUS [hPQ hPM]] := @giusti_8_5_localised_patch_geometry R n r hr (round rho) hRound hBound.
have hPS : P r rho `<=` small r.
  move=> x [y hy <-].
  exact: (@giusti_8_5_smaller_strip_preserved R n r y (@hUS y hy)).
have hPU : P r rho = [set x : E | strip r x /\ U rho (chart r x)].
  apply/seteqP; split=> x.
  - move=> [y hy <-]; split.
    + exact: (@hStrip _ (@hPS _ ltac:(by exists y))).
    by rewrite giusti_8_5_ball_boundary_chart_involutive.
  move=> [_ hx]; exists (chart r x)=> //.
  exact: giusti_8_5_ball_boundary_chart_involutive.
have hP x (hx : P r rho x) : norm_domain_interior NX (P r rho) x.
  move: hx; rewrite hPU=> hx.
  have hChartC := @giusti_8_5_ball_boundary_chart_regular R n r hr 0%N.
  have hChart0 := @norm_class_continuous R X X NX NX GX GX (strip r) (chart r) 0%N hChartC.
  have hC := @norm_class_zero_constant R X X NX NX GX (U rho) 0 hU.
  exact: (@norm_class_zero_composite_interior R X X X NX NX NX (strip r)
    (U rho) (chart r) (fun _ => 0) hChart0 hC x hx).
have hEq : chart r @` (P r rho) = U rho.
  apply/seteqP; split=> x.
  - by move=> [y [z hz <-] <-]; rewrite giusti_8_5_ball_boundary_chart_involutive.
  move=> hx; exists (chart r x); first by exists x.
  exact: giusti_8_5_ball_boundary_chart_involutive.
split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split.
- move=> x hx; have h := @hPQ x hx.
  change (is_true (`|x:E| < r)) in h.
  by rewrite inner_norm_topologyE in h.
split=> //; exists mass; split=> //; split=> //.
have hM := @giusti_8_5_ball_chart_image_measure R n r hr (U rho) hUS.
by rewrite /measure_restrict !setIT in hmE *; rewrite hM.
Qed.

Theorem giusti_10_3_physical_chart_differential r rho :
  0 < r -> 0 < rho -> rho < r/2 -> small r `<=` strip r ->
  exists L : R, 0 <= L /\
    (forall x i j, P r rho x -> Num.norm (D r x (e i) j) <= 3) /\
    (forall x y i j, P r rho x -> P r rho y ->
       Num.norm (D r x (e i) j-D r y (e i) j) <= L*NX (x-y)).
Proof.
move=> hr hRho hR hStrip.
pose K := (metric_closed_ball (0:XT) rho : set E).
have hKT := @euclidean_norm_closed_ball_compact R m (0:XT) rho.
have hKC : compact K.
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hKT.
  change (compact ((fun x : X => (x : E)) @` K)) in h.
  by rewrite image_id in h.
have hKS : K `<=` small r.
  move=> x hx.
  have hNX : NX x <= rho.
    move: hx; rewrite /K euclidean_norm_closed_ballE=> hx.
    change (is_true (NX (x-(0:X)) <= rho)) in hx.
    by rewrite subr0 in hx.
  have hB : `|x:E| < r/2.
    by rewrite inner_norm_topologyE; exact: le_lt_trans hNX hR.
  pose y := @euclidean_split R n x.
  have hB' : `|@euclidean_join R n y:E| < r/2.
    by rewrite /y euclidean_splitK.
  exact: (@giusti_8_5_flat_half_ball_coordinates R n r y.1 y.2 hB').1.
have hUK : U rho `<=` K.
  rewrite /K euclidean_norm_closed_ballE=> x hx.
  change (is_true (NX (x-(0:X)) <= rho)).
  by rewrite subr0; exact: ltW hx.2.
pose C := chart r @` K.
have hCS : C `<=` small r.
  move=> x [y hy <-].
  exact: (@giusti_8_5_smaller_strip_preserved R n r y (@hKS y hy)).
have hPC : P r rho `<=` C.
  by move=> x [y hy <-]; exists y; first exact: hUK y hy.
have hLip := @giusti_8_5_ball_chart_lipschitz R n r hr.
have hCC := @metric_lipschitz_compact_image R E E K (chart r)
  hKC ltac:(exists (3:R); split; first exact: ltr0n;
    split; first exact: ler0n; by move=> x y hx hy; exact: hLip.2 x y (@hKS x hx) (@hKS y hy)).
have [L [hL hLD]] := @giusti_8_5_chart_differential_lipschitz_on_compact R n r hr C hCC
  (subset_trans hCS hStrip).
exists L; split=> //; split.
- move=> x i j hx.
  have hXS := @hCS x (@hPC x hx).
  have hD0 := @current_map_differential_actual R m m (strip r) (chart r)
    (@giusti_8_5_ball_boundary_chart_regular R n r hr) x (@hStrip x hXS).
  have hN := @giusti_8_5_spherical_differential_norm R n r hr x (D r x) hD0 hXS (e i).
  rewrite coordinate_basis_inner_norm mulr1 in hN.
  exact: le_trans (@euclidean_coordinate_norm_bound R m j (D r x (e i))) hN.
move=> x y i j hx hy.
have eD : (D r x-D r y) (e i) j = D r x (e i) j-D r y (e i) j.
  have e0 : (D r x-D r y) (e i)+D r y (e i) = D r x (e i) by rewrite -hom_addE subrK.
  apply: (addIr (D r y (e i) j)).
  have he := congr1 (fun z : X => z j) e0.
  by rewrite ffunE in he; rewrite he subrK.
rewrite -eD.
exact: le_trans (@hom_entry_le_norm R m m (D r x-D r y) i j) (@hLD y x (@hPC y hy) (@hPC x hx)).
Qed.
End BoundaryChartPhysicalPatch.
