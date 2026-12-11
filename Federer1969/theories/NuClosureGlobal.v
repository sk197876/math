(** Federer (1969), 4.2.26, pp. 431–432. Finite modular
    mass gives an actual rectifiable representative in every
    degree. The ball-boundary argument closes the induction. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentAboveDimension
  IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentAlgebra RectifiableCurrentWitnesses
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityLocalReplacement
  MeasureAlmostUP MeasureAlmostBasic LebesgueScalarMeasure
  CurrentSlicesUP FlatChainsModNuCongruence FlatChainsModNuMass
  FlatChainsModNuSplit
  NuDeformationClasses NuDeformationMassZero NuClosureInduction
  NuBoundaryDensityBallSlices NuBoundaryChartCycle.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuClosureGlobal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Hypothesis hNu : (0 < nu)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation part m := (@nu_split_part R h2 n Full hFull nu m).
Local Notation Ball x r := (@current_slice_closed_sublevel R n Full
  (ball_distance x) r).
Local Notation L1 := (@lebesgue_scalar_measure R).

(** Source for [federer_4_2_26_finite_mass_rectifiable]:
    the global rectifiable lift in (4.2.16)^nu, p. 431,
    and the first assertion about finite-mass classes on p. 432. *)
Theorem federer_4_2_26_finite_mass_rectifiable m :
  @nu_closure_finite_mass_statement R h2 n nu m.
Proof.
apply: (@nu_closure_finite_mass_of_cycles R h2 n nu _ m).
move=> j ih T hT hMT hZ.
case: (leqP j.+1 n) => hDim; last first.
  rewrite (current_above_dimension hDim T).
  exists 0; split; last exact: nu_deformation_congruent_refl.
  exists (@closed_ball_index R n 0 1).
  exact: rectifiable_current_zero.
have hC : Cong j (bd j T) 0 by rewrite hZ; exact: nu_deformation_congruent_refl.
apply: (@nu_boundary_chart_cycle_rectifiable R h2 n nu j T hDim hNu
  hT hMT hC).
move=> x.
have hFinite := @nu_boundary_density_ball_boundary_finite_almost R h2 n nu j
  T hT hMT hC x.
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R)
  _ hFinite) => r hr _.
have hPart := @nu_boundary_density_ball_split R h2 n nu j T hT hMT x r.
have hBF := nu_global_boundary_integral_flat hPart.1.
apply: (@nu_deformation_rect_class_lift R h2 n nu j
  (bd j (part j.+1 (Ball x r) T))).2.
split; first exact hBF.
exact: ih _ hBF hr.
Qed.
End NuClosureGlobal.
