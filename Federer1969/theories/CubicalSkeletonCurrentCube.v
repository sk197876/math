(** Federer (1969), 4.2.5, p. 402: the oriented m dimensional cube
    belonging to z in Z^n_m (m > 0), formalised as L_z#(E^m restricted
    W), the image of the box current of 4.2.3 under the affine chart L_z
    of CubicalSkeletonCurrentChart.v; Federer's proof applies 4.2.3 to
    this form.  CubicalSkeletonCurrentOrientation.v proves that it
    equals Federer's [H^m restricted W'(z)] wedge e_lambda.  Proved here:
    the oriented cube is an integral current, hence normal (4.1.24,
    4.1.14); its support lies in Clos W'(z) and the support of its
    boundary in Clos W'(z) ~ W'(z). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerNormInequalities
  HilbertFormCompactness InnerMetric GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanCoordinateMetric
  AffineMaps LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentBoundarySupport FlatCurrentsUP NormalCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableImageIntegral
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary
  EuclideanCharacteristicCurrent EuclideanCharacteristicRestriction
  CurrentCharacteristicSupportClosure CharacteristicCurrentNullBoundary
  CoordinateBoxIntegralCurrent PolyhedralCurrentAlgebra PolyhedralCurrentFlat
  CurrentLocallyFlatBoundary ExteriorGrading FiniteExteriorPowers
  EuclideanCompactLebesgueData EuclideanOpenBoxMeasurability
  EuclideanOpenCoordinateBoxUP ClosedCoordinateBoxConvex
  ClosedCoordinateBoxGeometry
  FlatBoxRigidityRetraction FlatBoxRigiditySpace FlatBoxRigidityBox
  FlatBoxRigidityProduct FlatBoxRigidityAffine
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionGeometry
  CubicalSkeletonCurrentChart.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSkeletonCurrentCube.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation C j := (@current_space R h2 n FullX hFullX j).
Local Notation spt j := (@current_support R h2 n FullX hFullX j).
Local Notation bd j := (@current_boundary R h2 n j FullX hFullX).
Local Notation W := (@cubical_unit_box R m).
Local Notation hW := (@cubical_unit_box_coordinate R m).
Local Notation hWm := (open_coordinate_box_measurable hW).
Local Notation Q := (@euclidean_fundamental_restricted_current R h2 m W hWm).
Implicit Types (x z : X) (u v : Y).

(** Source for [cubical_oriented_cube]: the oriented m dimensional cube
    of z, L_z#(E^m restricted W) with W = (-1, 1)^m, Federer 4.2.5,
    p. 402 (4.2.3, p. 400, and 4.1.14). *)
Definition cubical_oriented_cube z : C m :=
  flat_box_affine_box_image h2 hW hWm (cubical_cube_chart_affine z).

Let hQFlat := proj1 (@flat_box_product_space R h2 k _ _ W hW hWm).
Let hBdQ := flat_current_boundary hQFlat.
Local Notation a0 := (@cubical_unit_corner R m (-1)).
Local Notation b0 := (@cubical_unit_corner R m 1).
Local Notation K0 := (@closed_coordinate_box_index R m a0 b0).

Let hCl : closed_coordinate_box a0 b0 = @cubical_closed_unit_box R m.
Proof. by rewrite -(proper_coordinate_box_closure hW) cubical_unit_box_closure.
Qed.

(** Source for [cubical_unit_box_polyhedral]: supporting lemma; the box current
    E^m restricted W (4.1.8, pp. 360-362) is the integral polyhedral current of
    the closed box [-1, 1]^m, with this box as compact index, as in the proof of
    Federer 4.1.28, p. 385; used for the oriented cubes of 4.2.5, p. 402. *)
Lemma cubical_unit_box_polyhedral :
  @integral_polyhedral_current_class R h2 m m FullY hFullY K0 Q.
Proof.
pose hCM := @euclidean_smooth_compact_lebesgue_measurable R m FullY K0.
have hGC : W `<=` smooth_compact_carrier K0.
  move=> u hu i; have /andP [hLow hHigh] := (hW.2 u).1 hu i.
  by apply/andP; split; exact: ltW.
have hSame := @characteristic_current_nested_null_difference R h2 m m
  W (smooth_compact_carrier K0) hWm hCM
  (e_lambda (@coordinate_basis R m) (ord_tuple m)) hGC
  (@proper_coordinate_box_null_boundary R m _ _ W hW).
change (@euclidean_characteristic_current R h2 m W hWm =
  @euclidean_characteristic_current R h2 m (smooth_compact_carrier K0) hCM)
  in hSame.
rewrite -(@euclidean_characteristic_current_restriction R h2 m W hWm) hSame.
exact: (@closed_coordinate_box_integral_current R h2 m _ _ hW.1 hCM).
Qed.

Section Lattice.
Variable z : X.
Hypothesis hz : cubical_lattice n m z.
Local Notation L := (@cubical_cube_chart R n m z).
Let hL := @cubical_cube_chart_affine R n m z.
Let hLLocal := @flat_box_affine_local R m n L hL.

(** Source for [cubical_cube_chart_lipschitz]: supporting lemma; L_z is
    Lipschitzian with constant n + 1, so that 4.1.14 (pp. 370-372) and the third
    proposition of 4.2.3 (p. 400) apply to it, Federer 4.2.5, p. 402. *)
Lemma cubical_cube_chart_lipschitz :
  @is_metric_lipschitz R YT XT FullY L.
Proof.
apply: (@metric_lipschitz_of_bound _ _ _ _ _ n.+1%:R).
split=> [|u v _ _]; first by rewrite ler0n.
rewrite !real_norm_metric_distanceE.
apply: le_trans (box_boundary_norm_coordinate_sum _) _.
have hb (i : 'I_n) : `|(L u - L v) i| <= NY (u - v).
  have -> : (L u - L v) i = L u i - L v i by rewrite !ffunE.
  case he: (cubical_even (z i)).
    have [j hj] := cubical_even_index_exists hz he.
    rewrite !(cubical_cube_chart_nth hz _ hj) opprD addrACA subrr add0r.
    have -> : u j - v j = (u - v) j by rewrite !ffunE.
    exact: euclidean_coordinate_norm_bound.
  rewrite !(cubical_cube_chart_odd hz _) ?he // subrr normr0.
  exact: inner_norm_nonnegative.
apply: le_trans (ler_sum _ (fun i _ => hb i)) _.
rewrite sumr_const card_ord -[_ *+ n]mulr_natl.
by apply: ler_wpM2r; [exact: inner_norm_nonnegative|rewrite ler_nat].
Qed.

Let hLCont : continuous (L : YT -> XT) :=
  metric_local_lipschitz_continuous_whole hLLocal.

(** Source for [cubical_closed_cell_compact]: supporting lemma; Clos W'(z) =
    L_z(Clos W) is compact, Federer 4.2.5, p. 402. *)
Lemma cubical_closed_cell_compact : @compact XT (cubical_closed_cell z).
Proof.
rewrite -(cubical_cube_chart_closed_image hz) -cubical_unit_box_closure.
rewrite (proper_coordinate_box_closure hW).
exact: (@continuous_compact YT XT L _ (continuous_subspaceT hLCont)
  (@closed_coordinate_box_norm_compact R m _ _)).
Qed.

(** Source for [cubical_closed_cell_index]: Clos W'(z) as a compact
    index of R^n (4.1.24, p. 380). *)
Definition cubical_closed_cell_index : smooth_compact_set hNX FullX :=
  @Build_smooth_compact_set R X NX hNX FullX (cubical_closed_cell z)
    (fun _ _ => I) cubical_closed_cell_compact.

(** Source for [cubical_oriented_cube_approximant]: supporting lemma; L_z#(E^m
    restricted W) is a Lipschitzian image of an integral polyhedral current,
    carried into Clos W'(z), Federer 4.1.24, p. 381; used for 4.2.5, p. 402. *)
Lemma cubical_oriented_cube_approximant :
  @is_rectifiable_image_approximant R h2 n m FullX hFullX
    cubical_closed_cell_index (cubical_oriented_cube z).
Proof.
exists m, FullY, hFullY, K0, L, (fun _ _ => I),
  cubical_cube_chart_lipschitz, Q, cubical_unit_box_polyhedral; split.
  move=> u hu; rewrite /= -(cubical_cube_chart_closed_image hz).
  by exists u=> //; rewrite -hCl.
rewrite /polyhedral_lipschitz_image /cubical_oriented_cube.
rewrite /flat_box_affine_box_image.
by f_equal; exact: Prop_irrelevance.
Qed.

(** Source for [cubical_oriented_cube_integral_supported]: the
    oriented cube of z belongs to I_(m, Clos W'(z))(R^n), Federer
    4.2.5, p. 402 (4.1.24, p. 381). *)
Lemma cubical_oriented_cube_integral_supported :
  @is_integral_current_supported_in R h2 n FullX hFullX m
    cubical_closed_cell_index (cubical_oriented_cube z).
Proof.
exact: rectifiable_image_approximant_integral
  cubical_oriented_cube_approximant.
Qed.

(** Source for [cubical_oriented_cube_integral]: the oriented cube of
    z belongs to I_m(R^n), Federer 4.2.5, p. 402. *)
Lemma cubical_oriented_cube_integral :
  is_integral_current (cubical_oriented_cube z).
Proof.
by exists cubical_closed_cell_index;
  exact: cubical_oriented_cube_integral_supported.
Qed.

(** Source for [cubical_oriented_cube_normal]: the oriented cube of z
    belongs to N_m(R^n) and its support lies in Clos W'(z), Federer
    4.2.5, p. 402 (4.1.24, p. 381). *)
Lemma cubical_oriented_cube_normal :
  normal_currents_supported_in cubical_closed_cell_index
    (cubical_oriented_cube z).
Proof.
exact: integral_current_normal_supported
  cubical_oriented_cube_integral_supported.
Qed.

(** Source for [cubical_oriented_cube_boundary_support]: the support
    of the boundary of the oriented cube of z lies in
    Clos W'(z) ~ W'(z), Federer 4.2.5, p. 402 (4.1.14 and 4.1.31). *)
Lemma cubical_oriented_cube_boundary_support :
  spt k (bd k (cubical_oriented_cube z)) `<=`
    cubical_closed_cell z `\` cubical_cell z.
Proof.
move=> x hx.
rewrite /cubical_oriented_cube /flat_box_affine_box_image in hx.
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 m n k
  _ _ _ _ _ _ _ _ _ hBdQ) in hx.
have [u hu <-] := @current_flat_lipschitz_pushforward_support R h2 m n k
  _ _ _ _ _ _ _ _ hBdQ x hx.
rewrite -(cubical_cube_chart_frontier hz); exists u=> //.
rewrite -cubical_unit_box_closure.
exact: (flat_box_product_space h2 hW hWm).2.2 u hu.
Qed.

End Lattice.

End CubicalSkeletonCurrentCube.
