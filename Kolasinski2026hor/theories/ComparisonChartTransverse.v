(** Kolasiński, Lemma 10.13(2). The tangent of the measurable
    part of a graph chart agrees almost everywhere with the
    tangent of the source set and is transverse to the projection. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness OrthogonalMaps EuclideanRectangularAdjoint
  LipschitzUP LipschitzBasic MetricBiLipschitzUP NormDifferentialUP Rademacher
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  HausdorffMeasure EuclideanLebesgueDimensions EuclideanRectifiableNullImage LipschitzMeasurableImages
  MeasureApproximateTangentUP FiniteMeasurableTangentRestriction EuclideanParametrizedDensityTangent.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry Approximation315SheetChart.
From Santilli2019d Require Import ApproximateValueMeasurability.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame DecaySheetRectifiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonChartTransverse.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation H := (@hausdorff_measure R (X n) m).
Variables (S : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (A : set (X n)) (D : set (X m)) (g : X m -> X l).
Local Notation w := (fun x : X m => (j x+i (g x):X n)).
Local Notation C := (w @` D).
Local Notation tangent B z := (measure_approximate_tangent_cone (hN n) (measure_restrict H B) m z).
Local Notation transverse B := ([set z : X n | forall v, tangent B z v -> p v = 0 -> v = 0]).

Theorem mk2_10_13_chart_tangent_transversality (Lip : R) :
  mk2_8_2_projections S p q -> is_metric_lipschitz_bound setT g Lip ->
  measure_measurable L D -> measure_measurable H A -> (H A < +oo)%E -> C `<=` A ->
  measure_almost_everywhere_on H C (transverse A).
Proof.
move=> frame lip_g measured_D measured_A finite_A included.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have [is_j [is_i [_ [_ [pj [qi [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
have norm_j x : N n (j x) = N m x := orthogonal_map_norm (IP m) (IP n) is_j x.
have norm_i y : N n (i y) = N l y := orthogonal_map_norm (IP l) (IP n) is_i y.
have lip_p : is_metric_lipschitz_bound setT (fun z : X n => (p z : X m)) 1.
  split; first exact: ler01.
  move=> x y _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (@menne_projection_contract R m l S p q (mk2_8_2_projections_menne frame) (x-y)).1.
have bilip := @menne_3_15_sheet_chart_bilipschitz R m l p j i pj pi0 norm_j norm_i g Lip lip_g lip_p.
have chart_lip := metric_lipschitz_of_bound bilip.1.
have measured_C := euclidean_lipschitz_measurable_image chart_lip measured_D.
have bilip_D : is_metric_bilipschitz_bound D w (2+Lip).
  split; first exact: metric_lipschitz_bound_restrict (fun _ _ => Logic.I) bilip.1.
  exact: (fun x y _ _ => bilip.2 x y Logic.I Logic.I).
have constant_large : 1 < 2+Lip.
  by apply: lt_le_trans (ltr1n R 2) _; rewrite lerDl; exact: lip_g.1.
have same_tangent := @finite_measurable_subset_approximate_tangent_equal R m n A C
  measured_A measured_C included finite_A.
have diff_g := @federer_3_1_6 R m l g (metric_lipschitz_of_bound lip_g).
have density_D := santilli_2_11_measurable_density_points measured_D.
have base_good := measure_almost_everywhere_and LM
  ((measure_almost_everywhere_on_implication _ _ _).1 density_D) diff_g.
pose good := [set x : X m | forall v, tangent C (w x) v -> p v = 0 -> v = 0].
have good_ae : measure_almost_everywhere_on L D good.
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (@measure_almost_everywhere_mono R (X m) L LM _ _ _ base_good).
  move=> x [density [G diff_G]] Dx.
  have [diff_W injective_W _] := @menne_3_15_sheet_chart_differential R m l p q j i
    pj pi0 qj0 qi norm_j norm_i g x G diff_G.
  have chart_tangent := @federer_3_2_17 R m n D w (2+Lip) x
    (j+hom_comp i G) bilip_D constant_large Dx injective_W diff_W
    (santilli_2_11_centered_zero_density (density Dx)).
  have cone := chart_tangent.2.2.2.1.
  have range_eq := chart_tangent.2.2.2.2.1.
  move=> v v_T pv; change (tangent C (w x) v) in v_T.
  rewrite cone range_eq in v_T.
  have [a _ value] := v_T.
  have a0 : a = 0.
    by move: pv; rewrite -value hom_addE hom_compE (linD (hom_linear p)) pj pi0 addr0.
  by rewrite -value a0 hom_addE hom_compE !(lin0 (hom_linear _)) addr0.
have zero := euclidean_lipschitz_null_image chart_lip good_ae.
have transverse_C : measure_almost_everywhere_on H C (transverse C).
  apply: (measure_null_subset measure_H _ zero)=> z [[x Dx <-] no_transverse].
  by exists x; first split.
have both := measure_almost_everywhere_and measure_H
  ((measure_almost_everywhere_on_implication _ _ _).1 same_tangent)
  ((measure_almost_everywhere_on_implication _ _ _).1 transverse_C).
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (@measure_almost_everywhere_mono R (X n) H measure_H _ _ _ both)=> z [same tr] Cz.
have same_z : tangent C z = tangent A z := same Cz.
move=> v Tv pv.
have TvC : tangent C z v by rewrite same_z.
exact: (tr Cz) v TvC pv.
Qed.

End ComparisonChartTransverse.
