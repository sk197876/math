(** Kolasiński, Lemma 9.3. At almost every base point of a
    measurable sheet, the tangent of the carrier is the graph
    of the sheet differential. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness OrthogonalMaps EuclideanRectangularAdjoint
  LipschitzUP LipschitzBasic MetricBiLipschitzUP NormDifferentialUP Rademacher
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  HausdorffMeasure EuclideanLebesgueDimensions EuclideanHausdorffLebesgue NullLipschitzArea LipschitzMeasurableImages
  MeasureApproximateTangentUP FiniteMeasurableTangentRestriction EuclideanParametrizedDensityTangent.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry Approximation315SheetChart.
From Santilli2019d Require Import ApproximateValueMeasurability.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSheetTangent.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation LM := (@euclidean_lebesgue_is_measure R k).
Local Notation H := (@hausdorff_measure R (X n) k).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (A : set (X n)) (D : set (X k)) (u : X k -> X l).
Local Notation w := (fun x : X k => (j x+i (u x):X n)).
Local Notation C := (w @` D).
Local Notation tangent B z := (measure_approximate_tangent_cone (hN n) (measure_restrict H B) k z).
Local Notation pi := (fun z : X n => (p z : X k)).

Theorem mk2_9_3_comparison_tangent_of_sheet (Lip : R) :
  mk2_8_2_projections T p q -> is_metric_lipschitz_bound setT u Lip ->
  measure_measurable L D -> measure_measurable H A -> (H A < +oo)%E -> C `<=` A ->
  measure_almost_everywhere_on L D [set a | exists F : Hom (E k) (E l),
    has_norm_differential (N k) (N l) setT u a F /\
    tangent A (w a) = range (j+hom_comp i F)].
Proof.
move=> frame lip_u measured_D measured_A finite_A included.
have measure_H := @hausdorff_measure_is_measure R (X n) k.
have [is_j [is_i [_ [_ [pj [qi [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
have norm_j x : N n (j x) = N k x := orthogonal_map_norm (IP k) (IP n) is_j x.
have norm_i y : N n (i y) = N l y := orthogonal_map_norm (IP l) (IP n) is_i y.
have projection x : pi (w x) = x.
  by rewrite /pi (linD (hom_linear p)) pj pi0 addr0.
have lip_p : is_metric_lipschitz_bound setT pi 1.
  split; first exact: ler01.
  move=> x y _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (@menne_projection_contract R k l T p q (mk2_8_2_projections_menne frame) (x-y)).1.
have bilip := @menne_3_15_sheet_chart_bilipschitz R k l p j i pj pi0 norm_j norm_i u Lip lip_u lip_p.
have chart_lip := metric_lipschitz_of_bound bilip.1.
have measured_C := euclidean_lipschitz_measurable_image chart_lip measured_D.
have bilip_D : is_metric_bilipschitz_bound D w (2+Lip).
  split; first exact: metric_lipschitz_bound_restrict (fun _ _ => Logic.I) bilip.1.
  exact: (fun x y _ _ => bilip.2 x y Logic.I Logic.I).
have constant_large : 1 < 2+Lip.
  by apply: lt_le_trans (ltr1n R 2) _; rewrite lerDl; exact: lip_u.1.
pose good := [set z : X n | tangent C z = tangent A z].
have same_tangent : H (C `\` good) = 0%E :=
  @finite_measurable_subset_approximate_tangent_equal R k n A C measured_A measured_C included finite_A.
have bad_base : L (pi @` (C `\` good)) = 0%E.
  rewrite -(euclidean_hausdorff_spherical_lebesgue (pi @` (C `\` good))).1.
  exact: (null_hausdorff_lipschitz_image lip_p same_tangent).
have same_base : measure_almost_everywhere_on L D [set a | good (w a)].
  apply: (measure_null_subset LM _ bad_base)=> a [Da outside].
  by exists (w a); [split; first exists a|exact: projection].
have diff_u := @federer_3_1_6 R k l u (metric_lipschitz_of_bound lip_u).
have density_D := santilli_2_11_measurable_density_points measured_D.
have base_good := measure_almost_everywhere_and LM
  ((measure_almost_everywhere_on_implication _ _ _).1 density_D)
  (measure_almost_everywhere_and LM diff_u ((measure_almost_everywhere_on_implication _ _ _).1 same_base)).
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (@measure_almost_everywhere_mono R (X k) L LM _ _ _ base_good).
move=> x [density [[F diff_F] same]] Dx.
have [diff_W injective_W _] := @menne_3_15_sheet_chart_differential R k l p q j i
  pj pi0 qj0 qi norm_j norm_i u x F diff_F.
have chart_tangent := @federer_3_2_17 R k n D w (2+Lip) x
  (j+hom_comp i F) bilip_D constant_large Dx injective_W diff_W
  (santilli_2_11_centered_zero_density (density Dx)).
exists F; split; first exact diff_F.
by rewrite -(same Dx) chart_tangent.2.2.2.1 chart_tangent.2.2.2.2.1.
Qed.

End ComparisonSheetTangent.
