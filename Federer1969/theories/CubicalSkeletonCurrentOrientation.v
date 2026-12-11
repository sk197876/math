(** Federer (1969), 4.2.5, p. 402: the oriented m dimensional cubes
    [H^m restricted W'(z)] wedge e_lambda with z in Z^n_m (m = k + 1),
    lambda in Lambda(n,m) and im lambda = {i : z_i is even}.  Such a cube
    is the current of 4.1.31, p. 389, of the submanifold W'(z) of R^n
    with the orienting field e_lambda | W'(z)
    (CubicalSkeletonCurrentCell.v).  Proved here: the oriented cube
    L_z#(E^m restricted W) of CubicalSkeletonCurrentCube.v has the
    defining action of [H^m restricted W'(z)] wedge e_lambda, and the two
    currents on R^n are equal.  The action is computed from the density
    form H^m wedge eta of CubicalSkeletonCurrentDensity.v (4.1.25,
    p. 383). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier RealNormUP
  NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading ExteriorMaps ExteriorNorm FiniteExteriorPowers
  GradedComponents ExteriorAlgebra ExteriorIndices LambdaComplements
  AlternatingForms AlternatingPairing
  CurrentCoefficientNorms
  CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentDensityUP CurrentDensityAction CurrentDensitySealed
  CurrentLipschitzHausdorffDensity
  CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure MeasureUP MeasureRestriction MeasurePushforward
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  SummableRealFunctionUP TotalScalarCutoff RestrictedTotalLone
  OpenSubspaceMeasure SubspaceBorelRegularMeasure
  InjectivePushforwardIntegral CovariantMeasureImage
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentSealed
  CubicalSkeletonParity CubicalSkeleton
  CubicalSkeletonCurrentChart CubicalSkeletonCurrentCube
  CubicalSkeletonCurrentFrame CubicalSkeletonCurrentCell
  CubicalSkeletonCurrentDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSkeletonCurrentOrientation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Local Notation C j := (@current_space R h2 n FullX hFullX j).
Variable z : X.
Hypothesis hz : cubical_lattice n m z.
Variable lam : Lambda n m.
Hypothesis hlam : Lambda_set lam = [set i : 'I_n | cubical_even (z i)]%SET.
Local Notation hmem := (@cubical_lambda_set_mem R n m z lam hlam).
Local Notation e_lam := (e_lambda (@coordinate_basis R n) (val lam)).
Local Notation B := (cubical_cell z).
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation H := (@hausdorff_measure R IX m).
Local Notation HT := (@hausdorff_measure R XT m).

(** Source for [cubical_oriented_cube_orientation_current]: supporting theorem;
    for every phi in D^m(R^n), L_z#(E^m restricted W)(phi) is the integral of
    <e_lambda, phi(b)> over b in W'(z) with respect to H^m, the defining action
    of [H^m restricted W'(z)] wedge e_lambda in 4.1.31, p. 389; Federer 4.2.5,
    p. 402. *)
Theorem cubical_oriented_cube_orientation_current :
  @is_submanifold_orientation_current R h2 n m FullX hFullX B
    (fun _ : BT => (e_lam : VT)) (@cubical_oriented_cube R h2 k n z).
Proof.
move=> phi.
have [hField hDensity] :=
  @cubical_oriented_cube_hausdorff_density R h2 k n z hz lam hmem.
have hA := @CurrentDensity.laws R h2 n m H
  (@hausdorff_measure_is_measure R IX m)
  (@current_area_hausdorff_measure_open_measurable R n m) _ hField phi.
rewrite -hDensity in hA.
pose f := fun x : X =>
  pairing e_lam (@current_test_value R h2 n FullX hFullX m phi x).
pose r := @current_value R h2 n FullX hFullX m
  (@cubical_oriented_cube R h2 k n z) phi.
have hHT : HT = H by apply: funext=> A; exact: inner_own_norm_hausdorff.
have hHm := @hausdorff_measure_is_measure R XT m.
have hCut : is_measure_integral HT
    (real_total_integrand (total_scalar_cutoff B f)) r%:E.
  rewrite hHT; apply: (measure_integral_graph_equivalent _ hA)=> x a.
  rewrite !real_total_integrand_graph /total_scalar_cutoff /f /pairing.
  by rewrite linearZ /= mulrC.
have hRestr := (restricted_real_integral_cutoff_iff hHm f r%:E
  (@cubical_cell_hausdorff_measurable R k n z hz)).2 hCut.
rewrite -(@open_subspace_measure_pushforward R XT B HT) in hRestr.
have hSource := @subspace_image_measure_laws R XT B HT hHm.
have hInj : injective (@set_val X B) by move=> a b h; exact: val_inj h.
have hBInt := (@injective_pushforward_integral_iff R BT X _ hSource
  (@set_val X B) (real_total_integrand f) hInj r%:E).2 hRestr.
apply: (measure_integral_graph_equivalent _ hBInt)=> b a.
by rewrite precompose_total_integrand_graph !real_total_integrand_graph.
Qed.

(** Source for [cubical_hausdorff_cube]: the oriented m dimensional
    cube [H^m restricted W'(z)] wedge e_lambda of z in Z^n_m with
    im lambda = {i : z_i is even}, the current of 4.1.31, p. 389, of the
    submanifold W'(z) of R^n with the orienting field e_lambda | W'(z),
    Federer 4.2.5, p. 402. *)
Definition cubical_hausdorff_cube : C m :=
  @SubmanifoldOrientationCurrent.value R h2 n m FullX hFullX B
    (fun _ : BT => (e_lam : VT)) (fun _ _ => Logic.I)
    (@cubical_cell_submanifold R k n z hz)
    (@cubical_cell_hausdorff_finite R k n z hz)
    (@cubical_cell_orienting_field R h2 k n z hz lam hmem).

(** Source for [cubical_oriented_cube_hausdorff]: supporting theorem; the
    oriented cube L_z#(E^m restricted W), to which Federer's proof applies
    4.2.3, equals the oriented cube [H^m restricted W'(z)] wedge e_lambda as a
    current on R^n, Federer 4.2.5, p. 402 (4.1.25, p. 383, and 4.1.31, p. 389).
    *)
Theorem cubical_oriented_cube_hausdorff :
  @cubical_oriented_cube R h2 k n z = cubical_hausdorff_cube.
Proof.
apply: (@current_values_extensional R h2 n m FullX hFullX)=> phi.
apply: EFin_inj; apply: (measure_integral_unique
  (cubical_oriented_cube_orientation_current phi)).
exact: (@SubmanifoldOrientationCurrent.laws R h2 n m FullX hFullX B
  (fun _ : BT => (e_lam : VT)) (fun _ _ => Logic.I)
  (@cubical_cell_submanifold R k n z hz)
  (@cubical_cell_hausdorff_finite R k n z hz)
  (@cubical_cell_orienting_field R h2 k n z hz lam hmem) phi).
Qed.

End CubicalSkeletonCurrentOrientation.

Arguments cubical_hausdorff_cube {R} h2 {k n z} hz {lam} hlam.
