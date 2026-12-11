(** Federer (1969), 4.1.28(3), p. 385:
    the original simplex parametrisation of 4.1.27,
    p. 384, supplies an unsigned compact source.
    Replace its open cube by the same compact
    closed cube using the proved null-boundary current
    identity of 4.1.23, pp. 379–380. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading FiniteExteriorPowers EuclideanOpenUnitCube
  EuclideanOpenCoordinateBoxUP EuclideanLebesgueDimensions MeasureUP
  EuclideanCharacteristicCurrent CurrentCharacteristicDensity
  SmoothCompactSet LipschitzUP LipschitzBasic NormMetricScaleContinuity
  ConvexHull ConvexTranslatedCombinations HomeomorphicImageClosure
  OrientedSimplexCurrentSealed PolyhedralCurrentGenerators
  CharacteristicCurrentNullBoundary ClosedCoordinateBoxGeometry
  EuclideanCompactLebesgueData SimplexCubeParametrisationUP
  SimplexCubeParametrisationSealed SimplexCubeSourceCurrent
  SimplexCubeCurrentImage SimplexCubeBarycentricExpansion
  SimplexCubeLipschitzRepresentative SimplexCubeRepresentativeImage
  CurrentSpaces CurrentOpenRestriction FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  UnsignedCurrentChartUP UnsignedCurrentChartAmbient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [simplex_cube_closed_source_current]: the
    open cube in 4.1.27 gives the same actual
    Euclidean current as its compact closure, as used
    for condition (3) in 4.1.28, p. 385.
    The zero-dimensional cube remains the original point. *)
Theorem simplex_cube_closed_source_current (R : realType)
    (h2 : (1+1:R)!=0) m :
  let A := @simplex_cube_source_index R m in
  let hA := @euclidean_smooth_compact_lebesgue_measurable R m (fun _ => True) A in
  @simplex_cube_source_current R h2 m =
    @euclidean_characteristic_current R h2 m (smooth_compact_carrier A) hA.
Proof.
move=> A hA.
pose X := R_n R m.
pose zero : X := 0.
pose one : X := [ffun _ => 1].
pose Cube := @euclidean_open_unit_cube R m.
have hBox : @is_euclidean_open_coordinate_box R m zero one Cube.
  split.
  - by move=> i; rewrite /zero /one !ffunE; exact: ltr01.
  - move=> x; split=> h i.
    + rewrite /zero /one !ffunE; exact: h i.
    + have hi := h i; by rewrite /zero /one !ffunE in hi.
have hClosure := @proper_coordinate_box_closure R m zero one Cube hBox.
have hNull := @proper_coordinate_box_null_boundary R m zero one Cube hBox.
have hCubeA : Cube `<=` smooth_compact_carrier A.
  exact: (@subset_closure (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m))) Cube).
have hRemainder : @euclidean_lebesgue_measure R m
    (smooth_compact_carrier A `\` Cube)=0%E.
  change (@euclidean_lebesgue_measure R m
    ((@closure (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R m))) Cube) `\` Cube)=0%E).
  rewrite hClosure; exact: hNull.
exact: (@characteristic_current_nested_null_difference R h2 m m
  Cube (smooth_compact_carrier A) (@simplex_cube_source_measurable R m) hA
  (e_lambda (@coordinate_basis R m) (ord_tuple m)) hCubeA hRemainder).
Qed.

Section SimplexUnsignedChart.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation MX := (real_norm_metric_space hNX).
Local Notation MY := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variable U : set Y.
Hypothesis hU : forall y, U y -> norm_domain_interior NY U y.
Variable K : smooth_compact_set hNY U.
Variable v : 'I_(m.+1) -> Y.
Hypothesis hHull : @polyhedral_simplex_vertex_hull R n m v `<=`
  smooth_compact_carrier K.

(** Source for [simplex_ambient_unsigned_chart_exists]: each
    admissible original simplex has one exact unsigned
    closed-cube chart in the original R^m, the
    first step of (1) to (3) in 4.1.28,
    p. 385. Its full hull stays in the
    original K, and no convexity of U is assumed. *)
Theorem simplex_ambient_unsigned_chart_exists :
  @is_ambient_unsigned_current_chart R h2 n m U hU
    (@open_oriented_simplex_current R h2 n m U hU v).
Proof.
pose A := @simplex_cube_source_index R m.
pose hA := @euclidean_smooth_compact_lebesgue_measurable R m FullX A.
pose Cell := @euclidean_characteristic_current R h2 m (smooth_compact_carrier A) hA.
pose Source := @simplex_cube_source_current R h2 m.
have hSource := @simplex_cube_closed_source_current R h2 m.
change (Source=Cell) in hSource.
have hFlat : @is_flat_current R h2 m m FullX hFullX Cell.
  rewrite -hSource; exact: (@simplex_cube_source_current_flat R h2 m).
have [G [O [hO [hAO [hLip [hClass [hValues hDifferential]]]]]]] :=
  @simplex_cube_lipschitz_representative_exists R n m v.
have hOnA : forall x, smooth_compact_carrier A x ->
    G x=@SimplexCubeParametrisation.value R n m v x.
  move=> x hx; exact: (@hValues x (@hAO x hx)).
have hContinuous : continuous (fun x : MX => (G x : MY)).
  have [L [_ [hL hBound]]] := hLip.
  apply: (@metric_fixed_lipschitz_continuous R MX MY G L hL).
  move=> x y; exact: (@hBound x y Logic.I Logic.I).
have hImageCube : G @` (@euclidean_open_unit_cube R m) `<=` smooth_compact_carrier K.
  move=> y [x hx <-].
  have hxA : smooth_compact_carrier A x := @subset_closure MX
    (@euclidean_open_unit_cube R m) x hx.
  rewrite (@hOnA x hxA).
  have hInImage : ((@SimplexCubeParametrisation.value R n m v) @`
      (@euclidean_open_unit_cube R m)) (@SimplexCubeParametrisation.value R n m v x).
    by exists x.
  have [t [hPositive [hSum hValue]]] :=
    @simplex_cube_image_positive_barycentric R n m v
      (@SimplexCubeParametrisation.value R n m v x) hInImage.
  apply: (@hHull _); rewrite hValue.
  apply: (@convex_weighted_sum R Y (@polyhedral_simplex_vertex_hull R n m v)
    (v ord0) m.+1 v t (@convex_hull_convex R Y [set y | exists i, v i=y])).
  - apply: convex_hull_includes; by exists ord0.
  - move=> i; apply: convex_hull_includes; by exists i.
  - move=> i; exact: ltW (@hPositive i).
  - exact: hSum.
have hClosedK : @closed MY (smooth_compact_carrier K).
  exact: compact_closed (@metric_hausdorff R MY) (smooth_compact_is_compact K).
have hImageA : forall x, smooth_compact_carrier A x -> U (G x).
  move=> x hx; apply: (smooth_compact_in_domain K).
  apply: hClosedK.
  apply: (@closureS MY (G @` (@euclidean_open_unit_cube R m))
    (smooth_compact_carrier K) hImageCube).
  apply: (@continuous_image_closure_subset MX MY G
    (@euclidean_open_unit_cube R m) hContinuous).
  by exists x.
have hReplace := @current_flat_lipschitz_pushforward_congruence R h2 m n m
  FullX FullY hFullX hFullY G (fun _ _ => Logic.I)
  (@metric_lipschitz_is_local R MX MY FullX G hLip) Cell Source hFlat
  (@simplex_cube_source_current_flat R h2 m) (esym hSource).
have hImage := @simplex_cube_representative_current_image R h2 n m v G hLip hOnA.
have hParam := @simplex_cube_current_parametrisation R h2 n m v.
exists A,hA,G,hLip,hImageA,hFlat.
exact (f_equal (fun S : @current_space R h2 n FullY hFullY m =>
  @current_open_restriction R h2 n m U FullY hU hFullY (fun _ _ => Logic.I) S)
  (eq_trans hReplace (eq_trans hImage hParam))).
Qed.

(** Source for [simplex_unsigned_chart_exists]: the original
    open-source form of the unsigned compact simplex
    chart used in 4.1.28(3), p. 385,
    with all degenerate and zero-dimensional simplex cases. *)
Theorem simplex_unsigned_chart_exists :
  @is_unsigned_current_chart R h2 n m U hU
    (@open_oriented_simplex_current R h2 n m U hU v).
Proof.
exact: ambient_unsigned_current_chart_original simplex_ambient_unsigned_chart_exists.
Qed.
End SimplexUnsignedChart.
