(** Federer (1969), 5.2.3, pp. 536–537: the homogeneous
    gradient estimate for a smooth solution of a constant
    strongly elliptic system, as used in 5.2.5, p. 538. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormMetric GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions
  NormRegularity NormRegularityOperations NormRegularityBilinear NormClassOneUP
  NormDifferentialUP NormDifferentialLocal NormDifferentialLocalAgreement NormOpenDomainLaws
  NormClassOneDirectionalField NormHigherCurveDerivativeUP
  SmoothCompactSet CompactSupportFunctionUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm MeasureUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralComparison RealTotalCharacteristicBounds RealSubsetIntegralGraph TotalScalarCutoff
  SummableRealFunctionUP SummableRealArithmetic EllipticSystemForms EllipticTestExtension
  EllipticCutoffIdentity EllipticCutoffDifferential
  ConstantEllipticHarmonic EllipticHomogeneousEnergyArgument.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HomogeneousEstimate.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation N := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun a : R^o => (`|a|)%R).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Local Notation S := [set x : T | U x].
Variable A : S_m H R^o 2.
Variables c M : R.
Hypothesis hM0 : 0 <= M.
Hypothesis hM : (symmetric_operator_norm GH.1 NR A <= M%:E)%E.
Hypothesis hStrong : is_strong_ellipticity_bound A c.
Variable f : X -> Y.
Hypothesis hHarmonic : is_constant_elliptic_harmonic U A f.
Variable b : X.
Variables r rho : R.
Local Notation Br := [set x : T | NX (x - b) < r].
Local Notation BR := [set x : T | NX (x - b) < rho].
Hypothesis hGap : r < rho.
Hypothesis hBR : BR `<=` S.
Local Notation Df := (@current_map_differential R m k U f).
Local Notation valA := (elliptic_form_value A).
Local Notation I := (fun (g : T -> R) (q : R) =>
  is_measure_integral mu (real_total_integrand g) q%:E).
Local Notation Isub := (fun (B : set T) (g : T -> R) (q : R) =>
  is_measure_subset_integral mu B (real_total_integrand g) q%:E).
Local Notation fm := (fun x : T => NY (f x) ^+ 2).
Local Notation gm := (fun x : T => N (Df x) ^+ 2).
Variables a p : R.
Hypothesis ha0 : 0 <= a.
Hypothesis hp0 : 0 <= p.
Hypothesis ha : Isub Br gm (a ^+ 2).
Hypothesis hp : Isub BR fm (p ^+ 2).

(** Source for [elliptic_homogeneous_cutoff_estimate]: the
    weak equation with test phi²f makes the energy of phi f
    equal to the energy of (D phi)f, Federer 5.2.3, p. 536.
    Apply strong ellipticity and the exact cutoff slope. *)
Theorem elliptic_homogeneous_cutoff_estimate (phi : X -> R^o) (L : R) :
  norm_class_all_orders GX GR setT phi ->
  (forall x, NX (x - b) <= r -> phi x = 1) ->
  @compact NT (@real_function_support R NT phi) ->
  @real_function_support R NT phi `<=` [set x | NX (x - b) < rho] ->
  0 <= L ->
  (forall x (D : Hom X R^o), has_norm_differential NX NR setT phi x D ->
    forall v, `|D v| <= L * NX v) ->
  Num.sqrt c * a <= Num.sqrt M * L * p.
Proof.
move=> hPhi hOne hK hSupp hL hDerivativeBound.
pose K := @real_function_support R NT phi.
pose C := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I) hK.
have hOff x : ~ K x -> phi x = 0 := @real_function_zero_off_support R NT phi x.
have hU (x : X) (hx : U x) : norm_domain_interior NX U x :=
  (@norm_class_continuous R X Y NX NY GX GY U f 0%N (hHarmonic.1 0%N) x hx).1.
have [Dphi hDphi] := (@norm_class_firstP R X R^o NX NR GX GR setT phi).1 (hPhi 1%N).
have hDP x := @norm_class_one_differential R X R^o NX NR setT phi Dphi hDphi x Logic.I.
pose P x := hom_comp (scalar_coefficient_linear_map (f x)) (Dphi x).
apply: (@elliptic_homogeneous_energy_argument R m k U A c M hM0 hM hStrong
  f hHarmonic b r rho hGap hBR a p ha0 hp0 ha hp phi L P hPhi hOne hK hSupp hL).
- move=> x hx.
  have hxK : ~ K x by move=> hxK; exact: hx (@hSupp x hxK).
  have hzero := @norm_differential_zero_off_compact R X R^o NX NR GX GR C phi Dphi hOff hDP x hxK.
  apply: hom_ext=> z.
  rewrite /P hzero hom_compE !hom_zeroE.
  change (0 *: f x = 0); exact: scale0r.
- move=> x _.
  exact: (@elliptic_cutoff_rank_one_bound R m k (Dphi x) (f x) L hL
    (hDerivativeBound x (Dphi x) (hDP x))).
move=> x hx.
have hD1 := @norm_differential_restrict R X R^o NX NR setT U phi x (Dphi x)
  (fun _ _ => Logic.I) (hU x hx) (hDP x).
have hD2 := @current_map_differential_actual R m k U f hHarmonic.1 x hx.
exact: (@elliptic_two_cutoff_differentials R m k U phi f x (Dphi x) (Df x) hD1 hD2).
Qed.
End HomogeneousEstimate.
