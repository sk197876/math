(** MK2, Lemma 6.11, p. 18. Assemble the signed densities
    on Sobolev representatives for the fixed coefficient path. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormTopologyAdapters
  HilbertFormCompactness RealNormUP NormMetric FiniteCoordinates NormDifferentialUP
  SymmetricForms EllipticSystemForms EllipticSymbolOperator EuclideanRankOneInner CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureSubsetIntegral SummableRealFunctionUP TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From MK2 Require Import EllipticCoordinates Ellipticity CoefficientPath WeakEllipticFlux WeakFluxDivergence
  SmoothDirichletDensity.
From MK2 Require Import DirichletSobolevSpace DirichletSobolevJets DirichletLoadSpace
  DirichletDensityOperator DirichletDensityPath DirichletSignedWeakEquation DirichletPathWeakFlux.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPathRepresentatives.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation rank i j := (@euclidean_rank_one_hom R m k (e i) (@coordinate_basis R k j)).
Local Notation hy := (@euclidean_inner_product R k).
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation Coeff := ('I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o).
Local Notation G := (@mk2_6_11_sobolev_gradient R m k).
Local Notation W := (@mk2_6_11_sobolev_hessian R m k).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hUM : measure_measurable Leb U).
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass : 0 <= mass).
Local Notation mu := (measure_restrict Leb U).
Hypothesis hVol : mu setT=mass%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation S := (@mk2_6_11_sobolev_coordinates R m k U hU p).
Local Notation Load := (@mk2_6_11_load_coordinates R E k mu p).
Local Notation sub f c := (is_measure_subset_integral Leb U (real_total_integrand f) c%:E).
Local Notation c a i j l b := (@elliptic_coefficient R m k a i j l b).
Variable a : X -> A.
Variable DA : Coeff.
Local Notation At t := (@mk2_6_11_path_coefficient R m k a t).
Local Notation Dt t := (fun i j l b x => t*:DA i j l b x).
Local Notation bDelta := (fun x => a x-b0).
Local Notation q a C v := (@mk2_6_11_weak_flux_partial R m k a (G v) (W v) C).
Local Notation rho a C := (@mk2_6_11_sobolev_density_hom R m k a C).
Local Notation D theta := (@current_map_differential R m k U theta).

Hypothesis hProduct : forall i j l b (f g : X -> R),
  L f -> L g -> Weak i f g ->
  let value := (fun x => c (bDelta x) i j l b*f x) in
  let deriv := (fun x => c (bDelta x) i j l b*g x+DA i j l b x (e i)*f x) in
  L value /\ L deriv /\ Weak i value deriv.

Theorem mk2_6_11_path_load_representative t v : S v ->
  Load (rho (At t) (Dt t) v) /\
  forall theta, is_elliptic_system_test U theta -> exists c0 : R,
    is_elliptic_energy U (At t) (D theta) (G v) (-c0) /\
    sub (fun x => hy (theta x) (rho (At t) (Dt t) v x)) c0.
Proof.
move=> hv.
have [_ [hG hW]] := @mk2_6_11_sobolev_jet_properties R m k U hU p v hv.
have hFlux := @mk2_6_11_fixed_path_weak_flux R m k U hU p mass hp hMass hVol a (G v) (W v) DA
  (fun i j => (hG i j).1) hW (fun i j l b => @hProduct i j l b _ _ (hG l b).1 (hW i l b).1 (hW i l b).2) t.
split.
- exact: (@mk2_6_11_flux_density_coordinate_lp R m k U p hp (q (At t) (Dt t) v) (fun i j => (hFlux i j).1)).
exact: (@mk2_6_11_signed_weak_flux_equation R m k U hU hUM (At t) (G v) (q (At t) (Dt t) v)
  (fun i j => (hFlux i j).2)).
Qed.

Lemma mk2_6_11_perturbed_load_representative v : S v -> Load (rho bDelta DA v).
Proof.
move=> hv.
have [_ [hG hW]] := @mk2_6_11_sobolev_jet_properties R m k U hU p v hv.
have hFlux := @mk2_6_11_weak_flux_partial_of_products R m k U hU p mass hp hMass hVol bDelta (G v) (W v) DA
  (fun i j l b => @hProduct i j l b _ _ (hG l b).1 (hW i l b).1 (hW i l b).2).
exact: (@mk2_6_11_flux_density_coordinate_lp R m k U p hp (q bDelta DA v) (fun i j => (hFlux i j).2.1)).
Qed.

Lemma mk2_6_11_laplace_load_representative v : S v ->
  Load (rho (fun _ => b0) (fun _ _ _ _ _ => 0) v).
Proof.
move=> hV.
have h := (mk2_6_11_path_load_representative 0 hV).1.
have e0 : At 0 = (fun _ => b0).
  by apply: funext=> x; rewrite /mk2_6_11_path_coefficient scale0r addr0.
have eD : Dt 0 = (fun _ _ _ _ _ => (0 : Hom X R^o)).
  do 5! apply: funext=> ?.
  exact: scale0r.
by rewrite e0 eD in h.
Qed.
End DirichletPathRepresentatives.
