(** Kolasiński, Lemmas 9.15 and 9.18. Keep the full-density
    part of a sheet base. Federer 3.2.17 then identifies the
    approximate tangent at each point of the resulting chart. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness OrthogonalMaps EuclideanRectangularAdjoint
  EuclideanBlockLinearMaps MetricBiLipschitzUP LipschitzUP LipschitzBasic NormDifferentialUP
  CoveringFamilyUP MetricBoundedClosureLaws
  EuclideanLebesgueDimensions EuclideanFullDensityCore EuclideanBiLipschitzTangentPlanes
  EuclideanJacobianMeasurable HausdorffMeasure MeasureUP MeasureBasic MeasureFiniteClosure MeasureSplit MeasureRestriction
  PartialFunctionUP MeasureApproximateTangentUP.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardRectifiableVarifolds.
From Menne2012 Require Import ProjectionPairGeometry Approximation315SheetChart.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame DecayComparisonCoordinates
  DecayComparisonJacobian DecaySheetRectifiability GraphTiltProjection AreaIntegrand.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetChartGeometry.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation GA := (projection_grassmann R n k).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (D : set (X k)) (u : X k -> X l) (Du : X k -> Hom (E k) (E l)) (Lip : R).
Local Notation w := (fun x : X k => (j x+i (u x):X n)).
Local Notation Dw x := (j+hom_comp i (Du x)).
Local Notation tangent A := (@approximate_tangent_plane R n k (measure_restrict H (w @` A))).

Theorem mk2_9_18_sheet_chart_geometry :
  mk2_8_2_projections T p q -> is_metric_lipschitz_bound setT u Lip ->
  metric_set_bounded D -> measure_measurable Leb D ->
  (forall x, D x -> has_norm_differential (N k) (N l) setT u x (Du x)) ->
  exists (A : set (X k)) (S : X k -> GA),
    A `<=` D /\ Leb (D `\` A)=0%E /\ measure_measurable Leb A /\
    metric_set_bounded A /\ is_metric_lipschitz setT w /\ @is_locally_rectifiable_set R n k (w @` A) /\
    (forall x, A x -> partial_function_graph (extended_euclidean_jacobian w) x
      (mk2_7_2_area_integrand (Du x))%:E) /\
    (forall x, A x -> partial_function_graph (tangent A) (w x) (S x) /\
      forall z, (set_val (S x) : Hom (E n) (E n)) z=z <-> (range (Dw x) z)).
Proof.
move=> frame lip_u bounded_D measured_D differential.
have [is_j [is_i [orth [_ [pj [qi [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
have norm_j x : N n (j x)=N k x := orthogonal_map_norm (IP k) (IP n) is_j x.
have norm_i y : N n (i y)=N l y := orthogonal_map_norm (IP l) (IP n) is_i y.
have lip_p : is_metric_lipschitz_bound setT (fun z : X n => (p z : X k)) 1.
  split; first exact: ler01.
  move=> x y _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (@menne_projection_contract R k l T p q (mk2_8_2_projections_menne frame) (x-y)).1.
have bilip := @menne_3_15_sheet_chart_bilipschitz R k l p j i pj pi0 norm_j norm_i u Lip lip_u lip_p.
have [A [inside [null full]]] := @euclidean_full_density_core_exists R k D measured_D.
have LM := euclidean_lebesgue_is_measure R k.
have measured_A : measure_measurable Leb A.
  have recover : D `\` (D `\` A)=A.
    apply/seteqP; split=> x.
    - move=> [Dx no]; case: (pselect (A x))=> Ax //.
      by exfalso; apply: no; split.
    by move=> Ax; split; [exact: inside x Ax|move=> [_ no]; exact: no Ax].
  rewrite -recover.
  exact: (measure_measurable_difference LM measured_D (measure_null_measurable LM null)).
have bounded_A := metric_bounded_subset inside bounded_D.
have bilip_A : is_metric_bilipschitz_bound A w (2+Lip).
  split; first exact: metric_lipschitz_bound_restrict (fun _ _ => Logic.I) bilip.1.
  by move=> x y _ _; exact: bilip.2 x y Logic.I Logic.I.
have lambda0 : 0 < 2+Lip.
  by apply: lt_le_trans (ltr0n R 2) _; rewrite lerDl; exact: lip_u.1.
have rect := @mk2_9_15_sheet_rectifiable_over R k l T p q u A setT Lip frame lip_u
  bounded_A measured_A (measure_measurable_whole LM).
rewrite preimage_setT setIT in rect.
pose F := hom_comp j (@euclidean_first_block_map R k l)+hom_comp i (@euclidean_last_block_map R k l).
have orth_F := mk2_9_13_comparison_coordinate_isometry is_j is_i orth.
have block x : Dw x = hom_comp F (@euclidean_first_injection_map R k l+
    hom_comp (@euclidean_last_injection_map R k l) (Du x)).
  apply: hom_ext=> y; rewrite hom_compE !hom_addE !hom_compE.
  change (j y+i (Du x y) =
    j (@euclidean_first_block_map R k l (@euclidean_first_injection R k l y+@euclidean_last_injection R k l (Du x y))) +
    i (@euclidean_last_block_map R k l (@euclidean_first_injection R k l y+@euclidean_last_injection R k l (Du x y)))).
  rewrite (linD (hom_linear (@euclidean_first_block_map R k l)))
    (linD (hom_linear (@euclidean_last_block_map R k l)))
    /euclidean_first_block_map /euclidean_last_block_map /=.
  by rewrite euclidean_first_block_injectionK euclidean_first_block_last_injection
    euclidean_last_block_injectionK euclidean_last_block_first_injection addr0 add0r.
have derivative x : A x -> has_norm_differential (N k) (N n) setT w x (Dw x) /\ injective (Dw x).
  move=> Ax.
  have [actual injective_w _] := @menne_3_15_sheet_chart_differential R k l p q j i
    pj pi0 qj0 qi norm_j norm_i u x (Du x) (differential x (inside x Ax)).
  by split.
have at_base x : exists S : GA, A x -> partial_function_graph (tangent A) (w x) S /\
    forall z, (set_val S : Hom (E n) (E n)) z=z <-> range (Dw x) z.
  case: (pselect (A x))=> Ax; last by exists T; move=> contrary; exfalso.
  have [actual injective_w] := derivative x Ax.
  have [S [is_S fixed]] := @mk2_injective_range_projector R n k (Dw x) injective_w.
  exists (projection_grassmann_of is_S)=> _; split; last exact fixed.
  have [approximate ordinary] := @euclidean_bilipschitz_tangent_planes R k n A w (2+Lip) x (Dw x)
    bilip_A lambda0 Ax injective_w actual (full x Ax).
  rewrite approximate_tangent_planeE approximate ordinary.
  apply/seteqP; split=> z.
  - move=> in_range; exists z; exact: (fixed z).2 in_range.
  move=> [y <-]; apply: (fixed (S y)).1.
  exact: orthogonal_projector_idempotent is_S y.
have [S all_tangent] := choice at_base.
exists A,S; split=> //; split=> //; split=> //; split=> //.
split; first exact: metric_lipschitz_of_bound bilip.1.
split=> //; split; last exact all_tangent.
move=> x Ax; apply: (@mk2_9_13_comparison_graph_jacobian R k l n F w x (Du x) orth_F).
by rewrite -block; exact: (derivative x Ax).1.
Qed.

End DecaySheetChartGeometry.
