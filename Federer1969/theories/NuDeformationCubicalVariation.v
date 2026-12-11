(** Federer (1969), 4.2.26, p. 431, (4.2.10)^nu.
    The oriented cubes used in the deformation have their original
    Hausdorff variation on the open cells. The boundaries of the
    individual cells carry no extra mass. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorIndices
  FiniteCoordinates FiniteExteriorPowers
  CurrentDomain CurrentSpaces CurrentCoefficientNorms
  CurrentSimpleVectorEuclideanNorm
  CurrentMassSealed CurrentMassFiniteAlgebra CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentFiniteMassRepresentation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentRepresentedDensityVariation CurrentScaledIntegrationRepresentation
  OpenCurrentDensityUP DistributionIntegrationRepresentationUP
  CubicalSkeleton CubicalSkeletonCurrentCell CubicalSkeletonCurrentCube
  CubicalSkeletonCurrentFrame CubicalSkeletonCurrentOrientation
  SubmanifoldOrientationUP SubmanifoldOrientationMeasure
  SubmanifoldOrientationCurrentRepresentation HausdorffMeasure
  OpenSubspaceMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasurePushforward MeasureRestriction MeasureDensityUP MeasureDensity
  MeasureDensityTransfer MeasureScaleIntegral SummableRealFunctionUP
  BorelRegularMeasureUP RadonBorelRegularity CurrentDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubicalVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation Q z := (@cubical_oriented_cube R h2 k n z).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation H := (@hausdorff_measure R XT m).
Local Notation rep :=
  (@is_integration_representable_current R h2 n m Full hFull).
Local Notation Gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m Full hFull T hT).
Local Notation Mt := (@CurrentMass.value R h2 n m Full hFull).

(** Source for [nu_deformation_cubical_scalar_variation]: a literal
    real coefficient on an oriented cube from Federer 4.2.5, p. 402,
    weights the original Hausdorff cell measure by its magnitude.
    This gives the cell reduction in the argument of 4.2.26, p. 431. *)
Lemma nu_deformation_cubical_scalar_variation z : cubical_lattice n m z ->
  forall c (hC : rep (c *: Q z)) (A : set XT),
    Gamma (c *: Q z) hC A = (`|c|%:E * H (cubical_cell z `&` A))%E.
Proof.
move=> hz c.
case: (eqVneq c 0)=> [->|hc].
  rewrite scale0r=> hC A.
  rewrite normr0 mul0e.
  have hm := @current_open_ambient_variation_measure R h2 n m Full hFull 0 hC.
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
  have hLe := measure_mono hm (subsetT A).
  by rewrite current_open_ambient_variation_total current_mass_zero in hLe.
move=> hC A.
pose B := cubical_cell z.
pose tau := @open_subspace_measure R XT Full (measure_restrict H B).
have [lam hlam] := cubical_lambda_exists hz.
pose hMem := @cubical_lambda_set_mem R n m z lam hlam.
pose hZeta := @cubical_cell_orienting_field R h2 k n z hz lam hMem.
pose zeta := fun _ : set_type (B : set XT) =>
  (e_lambda (@coordinate_basis R n) (val lam) : real_norm_metric_space
    (@current_vector_mass_real_norm R h2 n m)).
pose hB := @cubical_cell_submanifold R k n z hz.
pose hFinite := @cubical_cell_hausdorff_finite R k n z hz.
have [g [hOn [_ [_ [_ hRep]]]]] :=
  @submanifold_orientation_current_representation R h2 n m Full hFull
    B zeta (fun _ _ => Logic.I) hB hFinite hZeta (Q z)
    (@cubical_oriented_cube_orientation_current R h2 k n z hz lam hlam).
pose xi := fun x : UT => c *: g (set_val x).
have hCRep := @current_nonzero_scaled_integration_representation R h2 n m
  Full hFull tau (fun x : UT => g (set_val x)) (Q z) c hc hRep.
change (@is_current_integration_representation R h2 n m Full hFull
  (c *: Q z) tau xi) in hCRep.
pose hm := distribution_representation_measure hCRep.
pose hr := distribution_representation_radon hCRep.
have hField : @is_locally_integrable_open_current_density R h2 n m
    Full tau xi.
  exact: (conj (distribution_representation_weak_measurable hCRep)
    (distribution_representation_compact_norm hCRep)).
have hActual := @current_represented_original_variation R h2 n m Full hFull
  tau hm hr xi hField (c *: Q z) hCRep hC.
have hGood : measure_almost_everywhere tau [set x : UT | B (set_val x)].
  rewrite /measure_almost_everywhere /tau /open_subspace_measure
    /measure_restrict.
  have -> : B `&` (set_val @` (~` [set x : UT | B (set_val x)])) = set0.
    apply/seteqP; split=> [x [hB' [y hY e]]|x []].
    change (~ B (set_val y)) in hY.
    exfalso; apply: hY.
    by rewrite e.
  exact: measure_empty (@hausdorff_measure_is_measure R XT m).
have hEqual : measure_almost_equal tau
    (real_total_integrand (fun x => VN (xi x)))
    (real_total_integrand (fun _ => `|c|)).
  apply: (measure_almost_everywhere_mono hm _ hGood)=> x hx.
  pose b : set_type (B : set XT) := exist _ (set_val x) (mem_set hx).
  have hUnit : VN (g (set_val x)) = 1.
    change (VN (g (set_val b)) = 1).
    rewrite hOn current_simple_vector_euclidean_norm.
    - exact: (submanifold_orienting_unit hZeta b).
    by move=> _; exact: (submanifold_orienting_simple hZeta b).
  have hMass : VN (xi x) = `|c|.
    have hVN := (@current_vector_mass_real_norm R h2 n m).1.
    by rewrite /xi (real_seminorm_scale hVN) hUnit mulr1.
  by exists (`|c|%:E); rewrite !real_total_integrand_graph hMass.
have hcPos : 0 < `|c| by rewrite normr_gt0.
have hConstant := @current_dilation_constant_density R UT tau hm `|c|
  (borel_regular_is_regular hm (radon_borel_regular hm hr)) hcPos.
have hSame := @measure_density_almost_equal R UT tau _ hm _ _
  (measure_with_density_laws tau _) hEqual.
have hM : @NormalisedCurrent.measure R h2 n m Full hFull
    (c *: Q z) hC = measure_scale `|c| tau.
  rewrite hActual -hConstant.
  apply: funext=> S.
  exact: (measure_density_unique hSame (measure_with_density_laws tau _) S).
rewrite current_open_ambient_variation_actual hM.
rewrite /measure_pushforward /measure_scale -/(measure_pushforward
  (@set_val XT Full) tau A) /tau open_subspace_measure_pushforward.
by rewrite /measure_restrict setTI.
Qed.
End CubicalVariation.
