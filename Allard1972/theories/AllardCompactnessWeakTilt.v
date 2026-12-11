(** Allard (1972), proof of 6.3, p. 458.
    A continuous tilt weight preserves weak convergence.
    Its weighted measure on the limit vanishes where the
    limit has a constant tangent plane. The compact-set
    bound of 2.6(2)(c) then gives vanishing tilt mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  ExtendedRealOrderTopology PartialFunctionUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureDensity MeasureDensityNullSets RealFiniteDensityIntegral ContinuousRadonDensity
  ContinuousRealIntegrandMeasurable
  RadonMeasureUP RadonBorelRegularity MeasureIntegralUP MeasureConullZeroIntegral
  MeasureSubsetIntegral MeasureIntegralBounds MeasureIntegralUniqueness PartialZeroExtension
  BorelRegularMeasureUP CompactSupportFunctionUP CompactSupportFunctionLattice
  SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures
  AllardWeakTopology AllardWeakConvergence AllardDisintegration AllardExtendedLimits
  AllardVarifoldTangents.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessWeakTilt.
Variables (R : realType) (n k : nat).
Local Notation GB := (grassmann_bundle R n k).
Local Notation GA := (projection_grassmann R n k).
Variable w : GB -> R.
Hypotheses (continuous_w : continuous (w : GB -> R^o))
  (bounds_w : forall z, 0 <= w z <= 1).
Local Notation rho V := (measure_with_density V (real_total_integrand w)).
Local Notation Cc := (@compactly_supported_continuous_functions R GB).

Local Lemma allard_weighted_test_compact (f : GB -> R) : Cc f -> Cc (fun z => f z*w z).
Proof.
move=> [continuous_f compact_f]; split.
- change (continuous (fun z : GB => (f z*w z : R^o))).
  move=> z; exact (@continuousM R GB f w z (@continuous_f z) (@continuous_w z)).
- apply: (@real_function_compact_support_in_closed_set R GB _ (real_function_support f)
    compact_f (@real_function_support_closed R GB f)).
  by move=> z outside; rewrite (@real_function_zero_off_support R GB f z outside) mul0r.
Qed.

Local Lemma allard_weighted_test_value (V : set GB -> \bar R) (f : GB -> R) :
  is_varifold V -> Cc f -> radon_value (rho V) f = radon_value V (fun z => f z*w z).
Proof.
move=> is_V test_f.
have [measure_V radon_V] := is_V.
have [measure_rho radon_rho _ _ _] := allard_weight_density_facts is_V continuous_w bounds_w.
have regular_V := radon_borel_regular measure_V radon_V.
have w0 z := (andP (bounds_w z)).1.
have nonnegative := @continuous_radon_density_nonnegative R GB V measure_V w w0.
have meas_w := @continuous_radon_density_measurable R GB V measure_V radon_V w continuous_w.
have meas_f := @continuous_real_integrand_measurable R GB V f measure_V regular_V test_f.1.
have integral := radon_value_integral measure_rho radon_rho test_f.
have transfer := (@real_finite_density_integral_iff R GB V (rho V) measure_V w f
  (measure_with_density_laws V _) meas_w nonnegative meas_f _).1 integral.
exact: (esym (radon_valueP transfer)).
Qed.

Theorem allard_6_3_weighted_weak (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R) :
  (forall i, is_varifold (V_ i)) -> is_varifold V ->
  (V_ : nat -> allard_weak_space R GB) @ \oo --> (V : allard_weak_space R GB) ->
  ((fun i => rho (V_ i)) : nat -> allard_weak_space R GB) @ \oo -->
    (rho V : allard_weak_space R GB).
Proof.
move=> is_V_ is_V weak; apply/allard_2_6_2_b=> f f_compact.
have source := (allard_2_6_2_b V_ V).1 weak _ (allard_weighted_test_compact f_compact).
have -> : (fun i => radon_value (rho (V_ i)) f) = (fun i => radon_value (V_ i) (fun z => f z*w z)).
  by apply: funext=> i; exact: allard_weighted_test_value (is_V_ i) f_compact.
by rewrite (allard_weighted_test_value is_V f_compact).
Qed.

Theorem allard_6_3_weighted_compact_vanish (V_ : nat -> set GB -> \bar R)
    (V : set GB -> \bar R) (C : set GB) :
  (forall i, is_varifold (V_ i)) -> is_varifold V ->
  (V_ : nat -> allard_weak_space R GB) @ \oo --> (V : allard_weak_space R GB) ->
  compact C -> V [set z | w z != 0] = 0%E ->
  limn_esup (fun i => rho (V_ i) C) = 0%E.
Proof.
move=> is_V_ is_V weak compact_C null_w.
have weight_varifold W : is_varifold W -> is_varifold (rho W).
  move=> is_W; have [measure_W radon_W _ _ _] := allard_weight_density_facts is_W continuous_w bounds_w.
  by split.
have [D [count_D dense_D]] := @grassmann_bundle_separable R n k.
have weighted_weak := allard_6_3_weighted_weak is_V_ is_V weak.
have [_ upper] := (allard_2_6_2_c count_D dense_D (@grassmann_bundle_locally_compact R n k)
  (fun i => varifold_allard_radon (weight_varifold _ (is_V_ i)))
  (varifold_allard_radon (weight_varifold _ is_V))).1 weighted_weak.
have weight_null : rho V C = 0%E.
  pose f := partial_function_zero_extension (0 : extended_real_line R) C (real_total_integrand w).
  have zero : measure_almost_everywhere V [set z | partial_function_graph f z 0%E].
    apply: (measure_null_subset (varifold_measure is_V) _ null_w)=> z bad.
    apply/eqP=> wz; apply: bad.
    apply/partial_function_zero_extension_graph.
    case: (pselect (C z))=> hz; last by right.
    left; by rewrite real_total_integrand_graph wz.
  have integral_zero := @measure_almost_zero_integral R GB V (varifold_measure is_V) f zero.
  rewrite (measure_with_density_laws V _ C) /measure_subset_upper_integral.
  exact: (measure_upper_integral_unique (measure_upper_integral_specification _ _) integral_zero.2.1).
apply/le_anti/andP; split.
- rewrite -weight_null; exact: upper C compact_C.
- rewrite limn_esupE; apply: le_ereal_inf_tmp=> _ [N _ <-].
  apply: le_trans (measure_nonnegative (varifold_measure (weight_varifold _ (is_V_ N))) C) _.
  apply: ereal_sup_ubound; exists N; first exact: leqnn.
  by [].
Qed.

End CompactnessWeakTilt.
