(** Federer (1969), 4.3.11, p. 448: the two time products in 4.3.9(1),
    p. 445, retain rectifiability in the exact cylinder [0,1] times K.
    Apply 4.1.29, p. 386, on the convex cylinders of simplex generators,
    then use the product image law of 4.1.14, p. 371, and the mass bound
    of 4.1.8, p. 361. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerConvex ConvexHull EuclideanCartesianConvexGeometry
  EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanBlockLinearMaps
  EuclideanCartesianMap SmoothCompactSet LipschitzUP LipschitzBasic
  LipschitzNeighbourhoodRetractUP
  CurrentSpaces CurrentMassSealed FlatCurrentsUP FlatCurrentFinite
  CurrentCartesianDomain CurrentCartesianProductSealed CurrentCartesianProductBilinear
  CurrentHomotopyUP CurrentHomotopyDomain CurrentHomotopyTimeSegment
  CurrentCompactTimeCylinder CurrentFlatTimeCylinder
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  TopologicalGroupUP GeneratedAdditiveSubgroupUP PolyhedralCurrentGenerators
  PolyhedralCurrentAlgebra PolyhedralCurrentFlat
  RectifiableCurrentApproximationUP RectifiableCurrentBasic RectifiableCurrentAlgebra
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentMonotone
  RectifiableCurrentMassClosed RectifiableNeighbourhoodRetract RectifiableCurrentPushforward
  AdmissibleDeformationChainRectifiableReduction AdmissibleDeformationTimeProductZeroPoint
  AdmissibleDeformationIntervalProductRectifiable AdmissibleDeformationTimeProductMap
  AdmissibleDeformationTimeProductPushforward SliceIntegralConvexIndex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralTimeProduct.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable A : set R.
Hypothesis hA : @is_homotopy_parameter_interval R A.
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hN d)).
Local Notation AT := (@current_homotopy_time_domain R A).
Local Notation hAT := (@current_homotopy_time_domain_open R A hA).
Local Notation Time := (@current_homotopy_time_segment R A hA h2).
Local Notation CY d U := (@current_homotopy_product_domain R d A U).
Local Notation hCY d U hU := (@current_cartesian_domain_open R 1 d AT U hAT hU).
Local Notation Cyl d U K := (@current_compact_time_cylinder R d A U hA K).
Local Notation Prod d p U hU := (@CartesianCurrentProduct.value R h2 1 d 1 p
  AT U hAT hU Time).

(** Source for [slice_integral_simplex_cylinder_retract]: the cylinder
    over a simplex is convex by the block coordinates of 4.1.8, p. 360,
    and compact by 2.2.3(8), p. 61. Use 4.1.16, p. 373. *)
Local Lemma slice_integral_simplex_cylinder_retract N (U : set (R_n R N))
    (J : smooth_compact_set (hN N) U) :
  smooth_compact_carrier J !=set0 -> is_inner_convex (smooth_compact_carrier J) ->
  @is_metric_lipschitz_neighbourhood_retract R (M (1+N)%N) (CY N U)
    (smooth_compact_carrier (Cyl N U J)).
Proof.
move=> [x hx] hJ.
apply: slice_integral_convex_index_retract.
- exists (@euclidean_block_join R 1 N ((@euclidean_one_embed R 0),x)).
  apply/(@current_compact_time_cylinder_values R N A U hA J 0 x).
  by split=> //; rewrite lexx ler01.
- change (is_inner_convex (@euclidean_cartesian_set R 1 N
    [set a | (0 <= @euclidean_one_project R a <= 1)%R] (smooth_compact_carrier J))).
  exact: euclidean_cartesian_convex (@current_homotopy_unit_band_convex R A hA) hJ.
Qed.

(** Source for [slice_integral_time_polyhedral_rectifiable]: apply
    4.1.29, p. 386, on the convex cylinder over each generator of
    4.1.22, p. 379. The original Cartesian product is linear by
    4.1.8, p. 361. *)
Lemma slice_integral_time_polyhedral_rectifiable N p (U : set (R_n R N))
    (hU : forall x, U x -> norm_domain_interior (NX N) U x)
    (K : smooth_compact_set (hN N) U)
    (P : @current_space R h2 N U hU p) :
  @integral_polyhedral_current_class R h2 N p U hU K P ->
  @is_rectifiable_current_supported_in R h2 (1+N)%N (1+p)%N
    (CY N U) (hCY N U hU) (Cyl N U K) (Prod N p U hU P).
Proof.
move=> hP.
pose Rect := @is_rectifiable_current_supported_in R h2 (1+N)%N (1+p)%N
  (CY N U) (hCY N U hU) (Cyl N U K).
pose PTime := Prod N p U hU.
have hLinear := @current_cartesian_product_second_linear R h2 1 N 1 p
  AT U hAT hU Time.
have hZero : PTime 0 = 0.
  have hSum := hLinear 1 0 0.
  rewrite !scale1r addr0 in hSum.
  have := congr1 (fun T => T-PTime 0) hSum.
  by rewrite /= addrK subrr=> /esym.
have hRect := @rectifiable_current_subgroup R h2 (1+N)%N (1+p)%N
  (CY N U) (hCY N U hU) (Cyl N U K).
have hSub : is_subgroup (fun S T => S+T) (fun S => -S) 0 [set S | Rect (PTime S)].
  constructor.
  - by rewrite /= hZero; exact: subgroup_unit hRect.
  - move=> S T hS hT.
    have hSum := hLinear 1 S T.
    change (Rect (PTime (S+T))).
    by rewrite !scale1r in hSum; rewrite /PTime hSum; exact: subgroup_mul hRect _ _ hS hT.
  - move=> S hS.
    have hNeg := hLinear (-1) S 0.
    change (Rect (PTime (-S))).
    by rewrite /PTime in hZero; rewrite hZero !addr0 !scaleN1r in hNeg;
      rewrite /PTime hNeg; exact: subgroup_inv hRect _ hS.
have hGen : @polyhedral_simplex_generators R h2 N p U hU K `<=` [set S | Rect (PTime S)].
  move=> Q [v [hHull <-]].
  pose C := @polyhedral_simplex_vertex_hull R N p v.
  have hCU : C `<=` U by move=> x hx; exact: smooth_compact_in_domain K x (hHull x hx).
  pose J := @slice_integral_simplex_compact_index R N U p v hCU.
  have hJ : smooth_compact_carrier J `<=` smooth_compact_carrier K := hHull.
  pose S := @open_oriented_simplex_current R h2 N p U hU v.
  have hSP := @integral_polyhedral_current_generator R h2 N p U hU J v (@subset_refl _ C).
  have hSR := @integral_polyhedral_current_integral_supported R h2 N U hU J p S hSP.
  have hRectS := integral_current_is_rectifiable_supported hSR.
  have hSFlat := rectifiable_current_flat_supported hRectS.
  have hSGlob : @is_rectifiable_current R h2 N U hU p S by exists J.
  have hGlob := @current_time_product_rectifiable_law_holds R h2 N A hA U hU p S hSGlob.
  have hSFlatP := @flat_current_time_cylinder R h2 N p A U hA hU J S hSFlat.
  have hSupp := @flat_current_supported_support R h2 (1+N)%N (1+p)%N
    (CY N U) (hCY N U hU) (Cyl N U J) (PTime S) hSFlatP.
  have hC0 : C !=set0.
    exists (v ord0); apply: convex_hull_includes; by exists ord0.
  have hRet := @slice_integral_simplex_cylinder_retract N U J hC0
    (@convex_hull_convex R (R_n R N) _).
  have hRectP := (@rectifiable_neighbourhood_retract_index R h2 (1+N)%N
    (CY N U) (hCY N U hU) (Cyl N U J) hRet (1+p)%N (PTime S)).2 (conj hGlob hSupp).
  have hCyl : smooth_compact_carrier (Cyl N U J) `<=` smooth_compact_carrier (Cyl N U K).
    by move=> x [ht hx]; split; last exact: hJ _ hx.
  exact: (@rectifiable_current_compact_monotone R h2 (1+N)%N (CY N U)
    (hCY N U hU) (Cyl N U J) (Cyl N U K) hCyl (1+p)%N (PTime S) hRectP).
exact: (@generated_additive_subgroup_least _ _ _
  (@integral_polyhedral_current_class_laws R h2 N p U hU K)
  [set S | Rect (PTime S)] hSub hGen P hP).
Qed.

(** Source for [slice_integral_time_product_supported]: approximate
    in the defining mass norm of 4.1.24, p. 380. The image identity
    [0,1] times g#P = (1 times g)#([0,1] times P) is 4.1.14, p. 371. *)
Theorem slice_integral_time_product_supported N p (U : set (R_n R N))
    (hU : forall x, U x -> norm_domain_interior (NX N) U x)
    (K : smooth_compact_set (hN N) U)
    (T : @current_space R h2 N U hU p) :
  @is_rectifiable_current_supported_in R h2 N p U hU K T ->
  @is_rectifiable_current_supported_in R h2 (1+N)%N (1+p)%N
    (CY N U) (hCY N U hU) (Cyl N U K) (Prod N p U hU T).
Proof.
move=> hT.
apply: rectifiable_current_mass_closed=> e he.
have [Q [hQ hM]] := hT e he.
exists (Prod N p U hU Q); split; last first.
- have hFin := lt_trans hM (ltry e).
  have hLinear := @current_cartesian_product_second_linear R h2 1 N 1 p
    AT U hAT hU Time (-1) Q T.
  rewrite !scaleN1r !(addrC (- _)) in hLinear.
  rewrite -hLinear.
  exact: le_lt_trans (@current_homotopy_time_product_mass R h2 A hA N U hU p (T-Q) hFin) hM.
case: hQ=> d [Z [hZ [J [g [hImage [hLip [P [hP [hJK <-]]]]]]]]].
pose hG := metric_lipschitz_is_local hLip.
pose hPFlat : @is_flat_current R h2 d p Z hZ P :=
  ex_intro _ J (@integral_polyhedral_current_flat_supported R h2 d p Z hZ J P hP).
pose F := @euclidean_cartesian_map R 1 d 1 N (fun t : R_n R 1 => t) g.
pose hFImage := @current_time_product_map_image R d N A Z U g hImage.
pose hFLip := @current_time_product_map_local_lipschitz R d N A Z g hG.
have hRectP := @slice_integral_time_polyhedral_rectifiable d p Z hZ J P hP.
pose hFlatP : @is_flat_current R h2 (1+d)%N (1+p)%N (CY d Z) (hCY d Z hZ)
    (Prod d p Z hZ P) := ex_intro _ (Cyl d Z J) (rectifiable_current_flat_supported hRectP).
rewrite /polyhedral_lipschitz_image
  (@current_time_product_lipschitz_pushforward R h2 A hA d N p
    Z U hZ hU g hImage hG P hPFlat hFImage hFLip hFlatP).
pose V := @current_lipschitz_compact_image R (1+d)%N (1+N)%N
  (CY d Z) (CY N U) (hCY d Z hZ) F hFImage hFLip (Cyl d Z J).
have hV : smooth_compact_carrier V `<=` smooth_compact_carrier (Cyl N U K).
  rewrite /V current_lipschitz_compact_image_carrier.
  move=> y [x [ht hx] <-].
  change ((0 <= @euclidean_one_project R (@euclidean_block_split R 1 N (F x)).1 <= 1) /\
    smooth_compact_carrier K (@euclidean_block_split R 1 N (F x)).2).
  rewrite /F euclidean_cartesian_map_coordinates.
  by split; first exact: ht; last exact: hJK _ hx.
apply: (@rectifiable_current_compact_monotone R h2 (1+N)%N (CY N U)
  (hCY N U hU) V (Cyl N U K) hV (1+p)%N).
exact: (@rectifiable_current_lipschitz_pushforward R h2 (1+d)%N (1+N)%N
  (1+p)%N (CY d Z) (CY N U) (hCY d Z hZ) (hCY N U hU)
  F hFImage hFLip (Cyl d Z J) (Prod d p Z hZ P) hFlatP hRectP).
Qed.
End SliceIntegralTimeProduct.
