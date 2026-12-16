(** Kolasiński, Lemma 9.18, eq:decay:first-variation. The signed
    Euler action of a sheet equals minus its first variation under
    the lifted vertical test. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanRectangularAdjoint NormDifferentialUP RealNormUP RectifiableSetUP EuclideanJacobianMeasurable
  EuclideanLebesgueDimensions HausdorffMeasure LipschitzUP MeasureUP MeasureSubsetIntegral MeasureRestriction
  MeasureIntegralUniqueness SummableRealFunctionUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardSetVarifold AllardRectifiableVarifolds AllardFirstVariation
  AllardFirstVariationFunctional.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame HeightCylinderGeometry AreaIntegrand
  DecaySheetVerticalSupport DecaySheetFirstVariationIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetFlux.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation GA := (projection_grassmann R n k).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation area := (@mk2_7_2_area_integrand R k l).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (s r0 : R) (A : set (X k)) (u : X k -> X l) (D : X k -> Hom (E k) (E l)).
Local Notation chart := (fun x : X k => (j x+i (u x):X n)).
Local Notation M := (chart @` A).
Local Notation W := (@set_varifold R n k M).
Variable S : X k -> GA.
Variables (Dh : X k -> Hom (E k) (E l)) (NH : Hom (E k) (E l) -> R).
Variable dG : Hom (E k) (E l) -> Hom (Hom (E k) (E l)) R^o.
Variables (Z : E n -> E n) (DZ : E n -> Hom (E n) (E n)).

Local Notation flux := (real_total_integrand (fun x => dG (D x) (Dh x))).

Let sheet_geometry :=
  mk2_8_2_projections T p q /\ 0 < s /\ 0 < r0 /\
  is_metric_lipschitz setT chart /\ measure_measurable L A /\
  measure_measurable H M /\ @is_locally_rectifiable_set R n k M /\
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian chart) x (area (D x))%:E) /\
  (forall x, A x -> partial_function_graph (@approximate_tangent_plane R n k (measure_restrict H M))
    (chart x) (S x)) /\
  (forall x z, A x -> (set_val (S x) : Hom (E n) (E n)) z = z <->
    exists y, (j+hom_comp i (D x)) y = z) /\
  (forall x, A x -> mk2_closed_cylinder T 0 r0 r0 (chart x)) /\
  (forall x, A x -> N n (chart x) < 4*r0 -> N l (q (chart x)) <= N n (chart x)/4).

Theorem mk2_9_18_sheet_flux_integral :
  sheet_geometry -> is_first_variation_test_field setT Z DZ ->
  (forall z, 64*s <= N k (p z) -> DZ z = 0) ->
  (forall x, 64*s <= N k x -> Dh x = 0) ->
  (forall z, N l (q z) < 128*s -> DZ z = hom_comp i (hom_comp (Dh (p z)) p)) ->
  is_real_norm NH -> (forall x, A x -> has_norm_differential NH abs setT area (D x) (dG (D x))) ->
  is_measure_subset_integral L A flux (first_variation W DZ)%:E.
Proof.
move=> [frame [s0 [r00 [lips [measured_A [measured_M [rect_M data]]]]]]]
  test off off_Dh plateau norm_NH gradient.
have [jacobian [tangent [fixed [cylinder cone]]]] := data.
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have projection x : p (chart x) = x by rewrite (linD (hom_linear p)) pj pi0 addr0.
have vertical x : A x -> DZ (chart x) = hom_comp i (hom_comp (Dh x) p).
  move=> Ax; case: (lerP (64*s) (N k x))=> outside.
  - have outside_p : 64*s <= N k (p (chart x)) by rewrite projection.
    rewrite (off (chart x) outside_p) (off_Dh x outside).
    apply: hom_ext=> y; by rewrite !hom_compE !hom_zeroE (lin0 (hom_linear i)).
  have base : N k (p (chart x)) < 64*s by rewrite projection.
  have thin := @mk2_9_18_vertical_test_plateau_on_carrier R k l T p q s r0 (chart x)
    frame s0 r00 (cylinder x Ax) base (cone x Ax).
  by rewrite (plateau _ thin) projection.
exact: (@mk2_9_18_sheet_first_variation_integral R k l T p q A u D S Z DZ Dh NH (fun x => dG (D x))
  frame lips measured_A measured_M rect_M jacobian tangent fixed test vertical norm_NH gradient).
Qed.

Theorem mk2_9_18_sheet_flux_eq_variation (a : R) :
  mk2_8_2_projections T p q -> 0 < s -> 0 < r0 ->
  is_metric_lipschitz setT chart -> measure_measurable L A ->
  measure_measurable H M -> @is_locally_rectifiable_set R n k M ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian chart) x (area (D x))%:E) ->
  (forall x, A x -> partial_function_graph (@approximate_tangent_plane R n k (measure_restrict H M))
    (chart x) (S x)) ->
  (forall x z, A x -> (set_val (S x) : Hom (E n) (E n)) z = z <->
    exists y, (j+hom_comp i (D x)) y = z) ->
  (forall x, A x -> mk2_closed_cylinder T 0 r0 r0 (chart x)) ->
  (forall x, A x -> N n (chart x) < 4*r0 -> N l (q (chart x)) <= N n (chart x)/4) ->
  is_first_variation_test_field setT Z DZ ->
  (forall z, 64*s <= N k (p z) -> DZ z = 0) ->
  (forall x, 64*s <= N k x -> Dh x = 0) ->
  (forall z, N l (q z) < 128*s -> DZ z = hom_comp i (hom_comp (Dh (p z)) p)) ->
  is_real_norm NH -> (forall x, A x -> has_norm_differential NH abs setT area (D x) (dG (D x))) ->
  is_measure_subset_integral L A flux (-a)%:E ->
  a = - first_variation W DZ.
Proof.
move=> frame s0 r00 lips measured_A measured_M rect_M jacobian tangent fixed cylinder cone
  test off off_Dh plateau norm_NH gradient I_a.
have geometry : sheet_geometry by rewrite /sheet_geometry; repeat (first [assumption | split]).
have I_W := mk2_9_18_sheet_flux_integral geometry test off off_Dh plateau norm_NH gradient.
have signed := EFin_inj (measure_integral_unique I_a I_W).
by rewrite -signed opprK.
Qed.

End DecaySheetFlux.
