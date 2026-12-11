(** Federer (1969), 4.2.15, pp. 412–413, applied modulo nu
    as stated in (4.2.16)^nu on p. 431. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentBoundary CurrentSlicesUP
  IntegralCurrentClassesUP MeasureAlmostUP LebesgueScalarMeasure
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuSplit
  BoundaryRectifiabilityBallSlice NuDeformationStatement
  NuBoundaryDensityCarrierTheorem NuBoundaryChartGlobal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartCycle.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation GIF p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation Rect p := (@is_rectifiable_current R h2 n Full hFull p).
Local Notation Cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation part p := (@nu_split_part R h2 n Full hFull nu p).
Local Notation rectMod p := (@nu_deformation_in_class R h2 n nu p
  (@nu_rect_classes R h2 n Full hFull nu p)).
Local Notation Ball x r := (@current_slice_closed_sublevel R n Full
  (ball_distance x) r).
Local Notation L1 := (@lebesgue_scalar_measure R).

(** Source for [nu_boundary_chart_cycle_rectifiable]: combine the
    chart carrier and compact chart approximation in Federer 4.2.15,
    pp. 412–413, for the induction in (4.2.16)^nu on p. 431. *)
Theorem nu_boundary_chart_cycle_rectifiable (T : C m) :
  (m <= n)%N -> (0 < nu)%N -> GIF m T -> (Mnu m T < +oo)%E ->
  Cong j (bd j T) 0 ->
  (forall x : X, measure_almost_everywhere L1 [set r | 0 < r ->
    rectMod j (bd j (part m (Ball x r) T))]) ->
  exists S : C m, Rect m S /\ Cong m T S.
Proof.
move=> hmn hNu hTI hMT hCycle hRect.
have [K [psi [hChart [_ hCarrier]]]] :=
  @nu_boundary_density_chart_carrier R h2 n nu j hmn T
    hNu hTI hMT hCycle hRect.
exact: (@nu_boundary_chart_global_rectifiable R h2 n nu j T K psi
  hNu hTI hMT hChart hCarrier).
Qed.
End NuBoundaryChartCycle.
