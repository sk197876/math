(** Federer (1969), 4.2.9(3), pp. 406 and 408, and 4.2.26,
    p. 431. In degree zero the weight gives the total mass,
    so the first estimate keeps its coefficient one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentMassSealed
  CubicalRetraction CubicalRetractionSymmetry CubicalRetractionIntegralWeight
  AdmissibleDeformationUP DeformationTheoremDecomposition
  DeformationTheoremMass DeformationTheoremStatement
  FlatChainsModNuMass ExtendedRealOrderLimit RepresentingMeasureComparison
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureSplit MeasureIntegralUP
  RadonMeasureUP CharacteristicFunctionUP MeasureCharacteristicIntegral
  MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  NuDeformationTranslationIntegral NuDeformationUnitMassLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitWeightZero.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation f := (@cubical_weight_power R n).

(** Source for [nu_deformation_weighted_degree_zero]: the
    integral of u_0^0 equals the total mass when the translated
    zero set is null, as used in Federer 4.2.9, p. 408,
    and the modular deformation on p. 431. *)
Lemma nu_deformation_weighted_degree_zero (rho : set E -> \bar R) a :
  is_measure rho -> is_radon_measure rho -> (W rho 0 a < +oo)%E ->
  W rho 0 a = rho setT.
Proof.
move=> hm hr hFin.
have hNull := nu_deformation_weighted_integral_null hm hFin.
have hAE : measure_almost_everywhere rho (~` [set x | u 0 (x + a) = 0]).
  by rewrite /measure_almost_everywhere setCK.
pose F := partial_function_total (fun x : E => f 0 (a + x)).
pose G := real_total_integrand (fun _ : E => (1 : R)).
have hChar : is_characteristic_function [set: E] (fun _ : E => (1 : R)).
  by constructor=> [x _ //|x hx]; exfalso; exact: hx I.
have hI : is_measure_integral rho G (rho setT).
  exact: (measure_characteristic_integral hm hChar
    (measure_measurable_whole hm)).
have hEq : measure_almost_equal rho F G.
  apply: (measure_almost_everywhere_mono hm _ hAE).
  move=> x hx; have hx0 : u 0 (x + a) != 0 by apply/negP=> /eqP.
  exists 1%E; split; last exact/real_total_integrand_graph.
  change (f 0 (a + x) = 1%E).
  by rewrite /cubical_weight_power addrC (negbTE hx0) expr0 invr1.
have hW := (nu_deformation_weighted_integral_laws 0 a hm hr).1.
exact: (measure_integral_unique (measure_integral_almost_equal hm hW hEq) hI).
Qed.
End NuDeformationUnitWeightZero.

Section NuDeformationUnitMassZero.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation M d := (@CurrentMass.value R h2 n d Full hFull).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation Cube := (@cubical_unit_cube R n).
Local Notation gamma := (@deformation_theorem_constant R n).
Variable K : smooth_compact_set hNX Full.
Local Notation Limit d := (@nu_deformation_supported_rectifiable_limit
  R h2 n Full hFull nu d K).
Variable a : X.
Variable T : C 0%N.
Variable Rs : nat -> C 0%N.
Variable P : C 0%N.
Variable S : C 1%N.
Local Notation PR :=
  (fun i => @deformation_skeleton_part_zero R h2 n a (Rs i)).
Local Notation HR :=
  (fun i => @deformation_homotopy_part R h2 n 0 a (Rs i)).

(** Source for [nu_deformation_zero_unit_mass]:
    passing the ordinary estimates of Federer 4.2.9(3), p. 408,
    to the modular flat limits in the deformation on p. 431. *)
Theorem nu_deformation_zero_unit_mass :
  (0 < n)%N -> Cube a ->
  (forall i, is_admissible_degree_current (fun x => u 0 (x + a)) (Rs i)) ->
  Limit 0%N P PR -> Limit 1%N S HR ->
  extended_order_limit (fun i => M 0%N (Rs i)) (Mnu 0%N T) ->
  (Mnu 0%N P <= Mnu 0%N T)%E /\
  (Mnu 1%N S <= (gamma 0%N)%:E * Mnu 0%N T)%E.
Proof.
move=> hn ha hAdm hP hS hM.
have hOrd i := @deformation_mass_zero R h2 n hn a (Rs i) ha (hAdm i).
have hN : 0 < (n%:R : R) by rewrite ltr0n.
have hGamma : 0 < gamma 0%N.
  rewrite /deformation_theorem_constant; apply: mulr_gt0.
    by rewrite ltr0n.
  by rewrite exprn_gt0.
have hSL := extended_order_limit_scale hGamma hM.
split.
  exact: (nu_deformation_supported_rectifiable_limit_mass hP
    (fun i => (hOrd i).1) hM).
exact: (nu_deformation_supported_rectifiable_limit_mass hS
  (fun i => (hOrd i).2) hSL).
Qed.
End NuDeformationUnitMassZero.
