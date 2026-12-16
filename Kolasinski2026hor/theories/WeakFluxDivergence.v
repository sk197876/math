(** MK2, Lemma 6.11, p. 18. Sum the scalar weak derivative
    identities to express the true vector distribution as the
    integral of its divergence density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  CurrentMapDifferential EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralUniqueness RestrictedIntegralIdentity RealSubsetIntegralAgreement
  SummableRealFunctionUP EllipticFiniteTestIntegrals.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From MK2 Require Import WeakVectorTestCoordinates.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakFluxDivergence.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation dot := (@euclidean_inner_product R k).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Local Notation sv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation diff i theta := (sv (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta)).
Local Notation VT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation vv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (vv theta)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Variables (F W : 'I_m -> 'I_k -> X -> R).
Local Notation eF i j theta x := (F i j x * grad theta x (ex i) j).
Local Notation eW i j theta x := (W i j x * vv theta x j).

Definition mk2_6_11_weak_flux_density (x : X) : Y :=
  [ffun j => \sum_(i < m) W i j x].

Theorem mk2_6_11_weak_flux_divergence :
  (forall i j, has_weak_derivative hU (gt_one_coordinate_multiindex i) (F i j) (W i j)) ->
  forall theta : VT, exists a : R,
    Sub (fun x => \sum_(i < m) \sum_(j < k) eF i j theta x) (-a) /\
    Sub (fun x => dot (vv theta x) (mk2_6_11_weak_flux_density x)) a.
Proof.
move=> hWeak theta.
have [phi [hPhi hGrad]] := @mk2_6_11_weak_vector_test_coordinates R m k U hU theta.
have hConvert f b := @restricted_integral_zero_extension_iff R T Leb hm U
  (real_total_integrand f) b%:E hUM.
have hPair i j : exists b, Int (fun x => eF i j theta x) b /\ Int (fun x => eW i j theta x) (-b).
  have [_ _ hTest] := hWeak i j.
  have [b [hF hW]] := hTest (phi j).
  rewrite expr1 mulN1r in hW.
  exists b; split; apply: (hConvert _ _).2.
  - apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ hF)=> x hx.
    by rewrite (@hGrad i x j hx).
  apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ hW)=> x hx.
  by rewrite (@hPhi x j hx).
have hRow i : exists b : 'I_k -> R, forall j,
    Int (fun x => eF i j theta x) (b j) /\ Int (fun x => eW i j theta x) (-b j).
  have [b hb] := choice (hPair i); by exists b.
have [b hb] := choice hRow.
pose c := \sum_(i < m) \sum_(j < k) b i j.
have hF : Int (fun x => \sum_(i < m) \sum_(j < k) eF i j theta x) c.
  apply: (@elliptic_finite_test_integrals_sum R T mu hMu [the finType of 'I_m])=> i.
  apply: (@elliptic_finite_test_integrals_sum R T mu hMu [the finType of 'I_k])=> j.
  exact: (hb i j).1.
have hW : Int (fun x => \sum_(i < m) \sum_(j < k) eW i j theta x) (-c).
  rewrite /c -sumrN; under eq_bigr do rewrite -sumrN.
  apply: (@elliptic_finite_test_integrals_sum R T mu hMu [the finType of 'I_m])=> i.
  apply: (@elliptic_finite_test_integrals_sum R T mu hMu [the finType of 'I_k])=> j.
  exact: (hb i j).2.
exists (-c); split.
  by rewrite opprK; exact: (hConvert _ _).1 hF.
have e : (fun x => \sum_(i < m) \sum_(j < k) eW i j theta x) =
    (fun x => dot (vv theta x) (mk2_6_11_weak_flux_density x)).
  apply: funext=> x; rewrite exchange_big /dot.
  apply: eq_bigr=> j _.
  by rewrite /mk2_6_11_weak_flux_density ffunE [RHS]mulrC big_distrl.
rewrite -e.
exact: (hConvert _ _).1 hW.
Qed.
End WeakFluxDivergence.
