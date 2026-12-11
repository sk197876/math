(** Federer (1969), 4.5.9(5), pp. 491–492. At a reduced
    boundary point of the region both phases have positive upper
    density. Such points lie in the original core C. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric NormalTopSlab EuclideanLebesgueDimensions MeasureUP MeasureBasic
  MeasurableFunctionUP SummableRealFunctionUP MeasureRestriction MetricDensities
  HausdorffMeasure GaussGreenExteriorNormal GaussGreenExteriorNormalUniqueness
  GaussGreenHalfBallPhaseDensity SubgraphCurrentHead
  SubgraphCoreEssentialBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreReducedBoundary.
Variable R : realType.
(** Source for [gauss_green_half_density_positive_dim]:
    In every positive dimension the exterior-normal phase gives
    the half-volume lower bound for the subgraph reduced boundary
    comparison in Federer 4.5.9(5), p. 491. *)
Local Lemma gauss_green_half_density_positive_dim m
    (A : set (inner_metric_space (@euclidean_inner_productP R m))) (x u : R_n R
      m) :
  (0 < m)%N -> @is_gauss_green_exterior_normal R m A x u ->
  ((1/2:R)%:E <= upper_metric_density m
    (measure_restrict (@euclidean_lebesgue_measure R m) A) x)%E.
Proof.
case: m A x u=> [|m] A x u // _ hN.
exact: (@gauss_green_phase_half_density_lower_bound R m A x u hN).
Qed.

Variable n : nat.
Local Notation j := (n+1)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R j)).
Local Notation Leb m := (@euclidean_lebesgue_measure R m).
Local Notation hH := (@hausdorff_measure_is_measure R X n).
Local Notation H := (@hausdorff_measure R X n).
Variable f : R_n R n -> R.
Hypothesis hF : is_measure_measurable_function (Leb n) (real_total_integrand f).
Local Notation A := (subgraph_current_region f).
Local Notation C := (subgraph_current_core f).
(** Source for [subgraph_core_reduced_boundary]:
    The subgraph reduced boundary consists of points with an
    exterior normal as in Federer 4.5.5. This is the set B used
    in the proof of 4.5.9(5), p. 491. *)
Definition subgraph_core_reduced_boundary : set X :=
  [set x : X | exists u, @is_gauss_green_exterior_normal R j A x u].
Local Notation B := subgraph_core_reduced_boundary.

(** Source for [subgraph_core_reduced_boundary_subset]: the
    containment asserted at the beginning of 4.5.9(5), p. 491. *)
Lemma subgraph_core_reduced_boundary_subset : B `<=` C.
Proof.
move=> x [u hN].
apply: contrapT=> hC.
have hC' : ~ (@subgraph_current_core R n f) x := hC.
have hJ : (0 < j)%N by rewrite addn1.
have [hPos|hNeg] := @subgraph_core_contains_essential_boundary R n f hF x hC'.
- have hDensity := @gauss_green_half_density_positive_dim j A x u hJ hN.
  move: hDensity; by rewrite hPos.1 lee_fin ler_pdivrMr ?ltr0n // mul0r ler10.
have hComp := @gauss_green_exterior_normal_complement R j A x u hN.
have hDensity := @gauss_green_half_density_positive_dim j (~` A) x (-u) hJ
  hComp.
move: hDensity; by rewrite hNeg.1 lee_fin ler_pdivrMr ?ltr0n // mul0r ler10.
Qed.

(** Source for [subgraph_core_reduced_boundary_variation_carried]:
    the p.492 projection only uses variation carried by C, which
    follows from the exact Hausdorff variation on the reduced boundary. *)
Lemma subgraph_core_reduced_boundary_variation_carried (mu : set X -> \bar R) :
  mu = measure_restrict H B -> mu (~` C) = 0%E.
Proof.
move=> ->; rewrite /measure_restrict.
have -> : B `&` ~` C = set0.
  apply/seteqP; split=> x; last by move=> [].
  by move=> [hx hn]; apply: hn; exact: subgraph_core_reduced_boundary_subset x
    hx.
exact: measure_empty hH.
Qed.
End SubgraphCoreReducedBoundary.
