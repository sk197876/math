(** Allard (1972), proof of 5.1(1), pp. 444–445.
    Convert the terminal integral of the integrating
    factor against the normal Stieltjes measure into
    the squared normal projection integral on the
    printed half-open annulus. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom TensorUP RealMetricBackground BorelFunctionUP BorelFunctionBasic BorelRegularMeasureUP
  RadonBorelRegularity RadonMeasureUP
  MeasureUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  ContinuousRadonDensity ContinuousRealIntegrandMeasurable RealFiniteDensityIntegral
  RadonWeightedPushforwardIntegral MeasureDensity MeasurePushforward RealExponentialUP RealExponentialSealed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadialFirstVariation
  AllardRadialNormalDensity AllardRadialCumulativeMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialAnnulusIntegral.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation S := (real_line_metric R).
Local Notation normal := (@radial_normal_term R n k).
Local Notation radius := (@allard_bundle_radius R n k).
Local Notation Id := (hom_of_linear (linear_id E)).

Theorem allard_radial_normal_integral_transport (V : set GB -> \bar R) (phi : S -> R) :
  is_varifold V -> is_borel_function (phi : S -> S) -> forall a,
    is_measure_integral (allard_radial_normal_measure V) (real_total_integrand phi) a <->
    is_measure_integral V (real_total_integrand (fun z : GB => phi (radius z)*normal z)) a.
Proof.
move=> is_V borel_phi a.
pose W := measure_with_density V (real_total_integrand normal).
have [measure_W radon_W] := allard_radial_normal_density is_V.
have [measure_V radon_V] := is_V.
have radius_continuous : continuous radius.
  move=> z; exact: (continuous_comp (@grassmann_bundle_point_continuous R n k z)
    (@allard_base_radius_continuous R n z.1)).
have borel_profile : is_borel_function (fun z : GB => (phi (radius z) : S)).
  exact: (borel_function_composition (continuous_borel_function radius_continuous) borel_phi).
have measurable_profile (mu : set GB -> \bar R) (hm : is_measure mu) (hr : is_radon_measure mu) :
    is_measure_measurable_function mu (real_total_integrand (fun z : GB => phi (radius z))).
  have is_mu : is_varifold mu by constructor.
  exact (@varifold_borel_measurable R n k mu (fun z => phi (radius z)) is_mu borel_profile).
have normal_continuous : continuous (normal : GB -> S) := @allard_radial_normal_term_continuous R n k.
have measurable_normal := @continuous_radon_density_measurable R GB V measure_V radon_V normal normal_continuous.
have positive_normal := @continuous_radon_density_nonnegative R GB V measure_V normal
  (fun z => (andP (allard_radial_normal_term_bounds z)).1).
have transported := @real_total_pushforward_integral_iff R GB S W measure_W radius phi
  (measurable_profile W measure_W radon_W) a.
have weighted := @real_finite_density_integral_iff R GB V W measure_V normal (fun z => phi (radius z))
  (measure_with_density_laws V (real_total_integrand normal)) measurable_normal positive_normal
  (measurable_profile V measure_V radon_V) a.
exact: (iff_trans (iff_sym transported) weighted).
Qed.

Lemma allard_radial_annulus_profile (r s : R) (primitive : S -> R) (z : GB) :
  (if (r < radius z) && (radius z <= s)
    then ((radius z)^+k.+1)^-1 * RealExponential.exponential (primitive (radius z)) else 0)*normal z =
  if (r < radius z) && (radius z <= s)
  then ((radius z)^+k.+2)^-1 * RealExponential.exponential (primitive (radius z)) *
    N ((Id-(set_val z.2 : Hom E E)) z.1)^+2
  else 0.
Proof.
case: ifP=> _; last exact: mul0r.
change (((radius z)^+k.+1)^-1 * RealExponential.exponential (primitive (radius z)) *
    ((radius z)^-1 * N ((Id-(set_val z.2 : Hom E E)) z.1)^+2) =
  ((radius z)^+k.+2)^-1 * RealExponential.exponential (primitive (radius z)) *
    N ((Id-(set_val z.2 : Hom E E)) z.1)^+2).
have inverse_power : ((radius z)^+k.+2)^-1 = ((radius z)^+k.+1)^-1 * (radius z)^-1.
  by rewrite (exprS (radius z) k.+1) invfM mulrC.
rewrite inverse_power.
by ring.
Qed.

End RadialAnnulusIntegral.
