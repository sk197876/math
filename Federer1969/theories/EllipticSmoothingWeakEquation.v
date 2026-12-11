(** Federer (1969), 5.2.6, p. 541. The original
    distributional equation passes to the smooth
    regularization by commuting test differentiation
    with convolution and using the same matrix entries. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals constructive_ereal ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanRankOneInner HilbertFormCompactness InnerNorm EuclideanLebesgueDimensions
  RealNormUP NormDifferentialUP NormRegularity SymmetricForms
  Distributions CurrentMapDifferential EllipticSystemForms ConstantEllipticHarmonic
  MeasureSubsetIntegral SummableRealFunctionUP RealSubsetIntegralAgreement
  EllipticCoordinateEnergy EllipticScalarTestValues EllipticDistributionSystem
  EllipticLocalConvolutionTests EllipticFiniteTestIntegrals.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section EllipticSmoothingWeakEquation.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation B i j := (euclidean_rank_one_hom (e i) (v j)).
Variables U V : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x).
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation D W hW := (@distribution_smooth_derivatives R X R^o NX NS GX GS W hW).
Local Notation hD W hW := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS U hU).
Local Notation Dp W hW i := (@distribution_test_directional_derivative R X R^o NX NS GX GS
  W hW (E W hW) (ev W hW) (hE W hW) (D W hW) (hD W hW) (e i)).
Local Notation Dt i := (@distribution_directional_derivative R X R^o NX NS GX GS U hU
  (E U hU) (ev U hU) (hE U hU) (D U hU) (hD U hU) (e i)).
Local Notation grad := (@current_map_differential R m k V).
Variables (A : S_m H R^o 2) (T : 'I_k -> DD) (eps : R).
Variables (f : X -> Y) (Q : 'I_k -> DT V hV -> DT U hU).

(** Source for [elliptic_system_harmonic_from_test_actions]:
    the coordinate sum of Federer 5.2.6, pp. 540–541,
    is the homogeneous equation. The test transport
    commutes with the original first derivatives. *)
Theorem elliptic_system_harmonic_from_test_actions :
  norm_class_all_orders GX GY V f ->
  @is_elliptic_distributional_equation R m k U hU A T ->
  (forall i j l p, Q l (Dp V hV i p) = Dp U hU i (Q j p)) ->
  (forall i j p, is_measure_subset_integral mu V
    (real_total_integrand (fun x => grad f x (e i) j * tv V hV p x))
    (dv (Dt i (T j)) (Q j p))%:E) ->
  is_constant_elliptic_harmonic V A f.
Proof.
move=> hf hDistribution hComm hIntegral.
split=> // theta hTheta.
have [p [_ hp]] := @elliptic_system_test_scalar_coordinates R m k V hV theta hTheta.
pose coeff i j l q := elliptic_form_value A (B i j) (B l q).
pose summand i j l q x := coeff i j l q * (grad f x (e l) q * tv V hV (Dp V hV i (p j)) x).
pose a i j l q := coeff i j l q * dv (Dt l (T q)) (Dp U hU i (Q j (p j))).
have hTerm i j l q : is_measure_subset_integral mu V
    (real_total_integrand (summand i j l q)) (a i j l q)%:E.
  have h := hIntegral l q (Dp V hV i (p j)).
  rewrite (@hComm i j q (p j)) in h.
  exact: (elliptic_test_subset_integral_scale (euclidean_lebesgue_is_measure R m) _ h).
have hSum : is_measure_subset_integral mu V
    (real_total_integrand (fun x => \sum_(i < m) \sum_(j < k) \sum_(l < m) \sum_(q < k)
      summand i j l q x))
    (\sum_(i < m) \sum_(j < k) \sum_(l < m) \sum_(q < k) a i j l q)%:E.
  have hm := euclidean_lebesgue_is_measure R m.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> i.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> j.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> l.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> q.
  exact: hTerm.
have hValue := hDistribution (fun j => Q j (p j)).
change ((\sum_(i < m) \sum_(j < k) \sum_(l < m) \sum_(q < k) a i j l q) = 0) in hValue.
rewrite hValue in hSum.
apply: (@real_subset_integral_agreement R X mu V _ _ _ _ hSum)=> x hx.
rewrite (elliptic_form_symmetric_bilinear A).2.
rewrite elliptic_coordinate_energy.
rewrite pair_bigA.
apply: eq_bigr=> -[i j] _.
rewrite pair_bigA.
apply: eq_bigr=> -[l q] _.
rewrite /summand /coeff -(hp x j (e i) hx).
set u := tv V hV (Dp V hV i (p j)) x.
set v0 := grad f x (e l) q.
set a0 := elliptic_form_value A (B i j) (B l q).
by rewrite (mulrC (u*v0) a0) (mulrC u v0).
Qed.
(** Source for [elliptic_smoothed_system_harmonic]:
    the first sequence of equalities on p. 541 of
    Federer 5.2.6. The actual smooth regularization
    satisfies the homogeneous weak equation. *)
Theorem elliptic_smoothed_system_harmonic :
  0 < eps -> norm_class_all_orders GX GY V f ->
  @is_elliptic_distributional_equation R m k U hU A T ->
  (forall j p, @is_elliptic_local_test_convolution R m U V hU hV eps p (Q j p)) ->
  (forall i j p, is_measure_subset_integral mu V
    (real_total_integrand (fun x => grad f x (e i) j * tv V hV p x))
    (dv (Dt i (T j)) (Q j p))%:E) ->
  is_constant_elliptic_harmonic V A f.
Proof.
move=> he hf hEquation hQ hI.
apply: (elliptic_system_harmonic_from_test_actions hf hEquation _ hI)=> i j l p.
apply: (@elliptic_local_test_convolution_unique R m U V hU hV eps (Dp V hV i p)).
- exact: hQ.
- exact: (@elliptic_local_test_convolution_directional R m U V hU hV eps
    p (Q j p) (e i) he (hQ j p)).
Qed.
End EllipticSmoothingWeakEquation.
