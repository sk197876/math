(** Federer (1969), 5.2.3, pp. 535–536: if either side
    of the gradient has dimension one, the diagonal energy
    of every measurable field exists and has the stated
    lower bound. The integral can be positive infinity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerNorm InnerMetric HilbertFormCompactness NormMetric
  SymmetricForms SymmetricOperatorNorm MeasureUP MeasureRestriction MeasureRestrictionSupport
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureNonnegativeIntegral MeasureIntegralBounds
  MeasurableFunctionUP PartialFunctionUP PartialExtendedOrderLoci
  ExtendedPositivePower EllipticL2 EllipticL2SquaredIntegral EllipticSystemForms
  EllipticCoefficientContinuity EllipticPartialEnergy EllipticPartialEnergyDomain
  EllipticRankOneBounds EllipticLegendreNecessity EllipticPartialRankOneEnergy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PartialDiagonalEnergy.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation W := (inner_metric_space hH).
Local Notation NR := (fun z : R^o => (`|z|)%R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Local Notation S := [set x : T | U x].
Local Notation nu := (measure_restrict mu S).
Variable A : X -> S_m H R^o 2.
Variable f : partial_function T W.
Variables c M : R.

(** Source for [elliptic_partial_diagonal_energy_in_line_dimension]:
    the line-dimensional conclusion in Federer 5.2.3, pp. 535–536.
    The nonnegative energy integral exists by 2.4.4(2), p. 82,
    and the squared norm has its integral by 5.2.1, p. 532. *)
Theorem elliptic_partial_diagonal_energy_in_line_dimension :
  m = 1%N \/ k = 1%N -> @open NT U -> 0<c -> c<=M ->
  is_elliptic_coefficient_continuous NX GH U A ->
  (forall x, U x -> is_strong_ellipticity_bound (A x) c) ->
  (forall x, U x -> (symmetric_operator_norm GH.1 NR (A x)<=M%:E)%E) ->
  is_measure_measurable_function nu f ->
  exists b : \bar R,
    is_measure_integral nu (elliptic_partial_energy_integrand A f f) b /\
    (c%:E * extended_positive_power (elliptic_l2_norm nu f) 2%R<=b)%E.
Proof.
move=> hDim hU hc hcM hA hStrong hBound hF.
pose hm := euclidean_lebesgue_is_measure R m.
pose hn := measure_restrict_is_measure hm S.
pose G := elliptic_partial_energy_integrand A f f.
have hM : 0<M := lt_le_trans hc hcM.
have hGM : is_measure_measurable_function nu G :=
  @elliptic_partial_energy_on_domain_measurable R m k U A f f M hU hM hBound hA hF hF.
have hUae : measure_almost_everywhere nu S :=
  @measure_restrict_outside_null R T mu hm S (~` S) (fun x hx=>hx).
have hAe := measure_almost_everywhere_and hn hUae (measurable_function_domain hF).
have hG0 : measure_almost_everywhere nu (partial_extended_nonnegative_locus G).
  apply: (measure_almost_everywhere_mono hn _ hAe)=> x [hx [v hv]].
  exists (elliptic_form_value (A x) v v)%:E; split.
  - apply/elliptic_partial_energy_integrand_graph; by exists v,v.
  rewrite lee_fin.
  apply: le_trans _ (@elliptic_rank_one_bound_in_line_dimension R m k (A x) c hDim
    (fun u w=> @elliptic_legendre_necessity R m k (A x) c (hStrong x hx) u w) v).
  exact: mulr_ge0 (ltW hc) (sqr_ge0 _).
have hs := @elliptic_l2_squared_integral R T nu H Q hH f hn hF.
have [hb _] := @nonnegative_measurable_function_integral R T nu hn G hGM hG0.
exists (measure_lower_integral nu G); split; first exact: hb.
exact: (@elliptic_partial_strong_energy_lower_bound_in_line_dimension R m k U A c _ _ f
  hDim hc hStrong hF hs hb).
Qed.
End PartialDiagonalEnergy.
