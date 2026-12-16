(** MK2, Lemma 6.11, p. 18, (4). The signed Lp density of
    the adjoint operator controls its gradient. Use the actual
    compact test functionals and the Poincare and Menne estimates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanHorizontalDimension InnerMetric InnerNorm InnerNormedTopology
  InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  SymmetricForms SymmetricOperatorNorm CurrentMapDifferential EllipticSystemForms EllipticTestExtension GramSchmidt OrthonormalisationUP
  Distributions SmoothTestEvaluation SubspaceCarrier TotalMeasurableFunctionSpace MeasureLpNormTotal
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP
  RealIntegralLinearMapExistence RealMetricBackground BorelFunctionUP TopologicalBorel MeasurableFunctionUP PartialFunctionBasic
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP ConjugateExponents
  ExtendedRealOrderLimit RealPower.
From GT2001 Require Import SobolevGradientLength.
From MK2 Require Import Ellipticity.
From MK2 Require Import DirichletSignedWeakEquation DirichletMenneGradient DirichletTestGradientEmbedding
  DirichletGradientLpNorm DirichletVolumePairing DirichletCompactTestPoincare.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletGradientFromDensity.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation RT := (real_line_metric R).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation B := [set x : E | `|x|<1].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) B).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Hypotheses (hB : forall x, B x -> norm_domain_interior NX B x) (hBB : borel_set B)
  (hBM : measure_measurable Leb B).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY B hB).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY B hB).
Local Notation d phi := (@current_map_differential R m k B phi).
Local Notation dFull phi := (@current_map_differential R m k setT phi).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation len f := (fun x : X => NH (f x)).
Local Notation L t := (total_scalar_lp mu t%:E).
Local Notation N t := (finite_total_scalar_lp_norm mu t%:E).
Local Notation FM := (GRing.Lmodule.clone R (E -> HN) _).
Local Notation hSub := (@total_measurable_normed_subspace R E H NH GH mu hm).
Local Notation value := (@subspace_val R FM hSub).
Local Notation G := (@mk2_6_11_test_gradient_map R m k B hB).
Local Notation Norm t := (@total_measurable_lp_norm R E H NH GH mu hm t).

Theorem mk2_6_11_unit_ball_gradient_bound_from_volume_density p : 2 <= p ->
  exists eps C, 0 < eps <= 1/2 /\ 0 <= C /\
  forall (a : X -> A) (F : X -> H) (f : X -> Y) b (phi : nat -> X -> Y) (b_j : nat -> R),
    (forall x, B x -> (op (b0-a x)%R <= eps%:E)%E) ->
    (forall v w, is_borel_function (fun x : E => (elliptic_form_value (a x) v w : RT))) ->
    M F -> I (fun x => (len F x)^+2) b -> L p (len F) ->
    (forall j, L p (fun x => f x j)) ->
    (forall j, is_elliptic_system_test B (phi j)) ->
    (forall j, M (fun x => d (phi j) x-F x) /\ I (fun x => (NH (d (phi j) x-F x))^+2) (b_j j)) ->
    extended_order_limit (fun j => (b_j j)%:E) 0 ->
    (forall theta, is_elliptic_system_test B theta -> exists c : R,
      I (fun x => elliptic_form_value (a x) (F x) (d theta x)) (-c) /\ I (fun x => dotY (f x) (theta x)) c) ->
    N p (len F) <= C*N p (fun x => NY (f x)).
Proof.
move=> hp.
have [u hu] := @euclidean_hom_ordinal_basis_exists R m k.
have [e [he hO]] := @orthonormal_basis_exists R H dot hH (m * k)%N u hu.
have hOrtho := orthonormalisation_orthonormal hO.
have [eps [C [heps [hC hEst]]]] := @mk2_6_11_gradient_estimate_from_signed_test_functional R n k DT
  (m * k)%N e hOrtho he p hp.
pose rho := real_power (omega/omega) (m%:R)^-1.
pose P := rho * m%:R.
have hP : 0 <= P := mulr_ge0 (real_power_nonnegative _ _) (ler0n R m).
have hK0 : 0 <= k%:R * P := mulr_ge0 (ler0n R k) hP.
exists eps,(C * (k%:R * P)); split=> //; split; first exact: mulr_ge0 (ltW hC) hK0.
move=> a F f b phi b_j hNear hBorel hF hQuad hLp hLoad hPhi hErr hLim hWeak.
have hp1 : 1 < p := lt_le_trans (ltr1n R 2) hp.
pose q := finite_conjugate_exponent p.
have hq := finite_conjugate_exponent_strict hp1.
have [hVol hOmega] := @euclidean_unit_ball_volumeE R m.
have hTest theta := @mk2_6_11_compact_vector_test_poincare R m k B hB hBB q omega
  ltac:(by rewrite ltn0Sn) hq hOmega hVol theta.
pose C0 theta := P * N q (len (dFull (tv theta))).
have hN t g : L t g -> 0 <= N t g.
  exact: (@function_seminorm_nonnegative R E (L t) (N t) (@finite_total_scalar_lp_norm_laws R E mu hm t%:E) g).
have hC0 theta : 0 <= C0 theta := mulr_ge0 hP (hN _ _ (hTest theta).1).
pose hPair theta x := dotY (f x) (tv theta x).
have hI theta := @mk2_6_11_volume_test_holder R E k mu hm p hp1 f (tv theta) (C0 theta)
  (hC0 theta) hLoad (hTest theta).2.2.
have hLinear c (theta psi : DT) x : hPair (c*:theta+psi) x=c*hPair theta x+hPair psi x.
  rewrite /hPair /distribution_test_value smooth_test_values_linear /=.
  by rewrite (bilDr (inner_bilinear hY)) (bilZr (inner_bilinear hY)).
have [S hS] := @real_integral_linear_map_exists R E DT mu hm hPair hLinear
  ltac:(by move=> theta; have [v [hv _]] := hI theta; exists v).
pose lenLoad := fun x => NY (f x).
pose K := (k%:R * P) * N p lenLoad.
have hL0 := @gt_sobolev_gradient_length_lp R E k mu hm p (ltW hp1) f hLoad.
have hK : 0 <= K := mulr_ge0 hK0 (hN _ _ hL0).
have eG theta : (fun x => NH (value (G theta) x))=len (dFull (tv theta)).
  apply: funext=> x.
  by rewrite mk2_6_11_test_gradient_mapE.
have hLG theta : L q (fun x => NH (value (G theta) x)) by rewrite eG; exact: (hTest theta).1.
have hCoord theta i := @mk2_6_11_measurable_gradient_dual_coordinate_lp R E H mu hm dot hH q
  (m * k)%N e he hOrtho (G theta) i (hLG theta).
have hBound theta : ((`|S theta|)%:E <= K%:E * Norm q (G theta))%E.
  have heN := @mk2_6_11_measurable_gradient_normE R E H mu hm dot hH q (ltW hq) (G theta) (hLG theta).
  rewrite heN eG -EFinM lee_fin.
  have [v [hv hV]] := hI theta.
  have eS : v=S theta := EFin_inj (measure_integral_unique hv (hS theta)).
  rewrite -eS.
  apply: le_trans hV _.
  have e0 : k%:R * N p lenLoad * C0 theta = K * N q (len (dFull (tv theta))).
    by rewrite /K /C0; ring.
  by rewrite e0.
have hMatch theta : is_elliptic_system_test B theta -> exists psi : DT,
    measure_almost_everywhere mu [set x | value (G psi) x=d theta x] /\ I (fun x => elliptic_form_value (a x) (F x) (d theta x)) (-S psi).
  move=> ht.
  have [psi ePsi] := @mk2_6_11_realize_elliptic_system_test R m k B hB theta ht.
  exists psi; split.
  - have hOn := @measure_restrict_almost_everywhere_set R E Leb (@euclidean_lebesgue_is_measure R m) B.
    apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hOn)=> x hx.
    change (value (G psi) x=d theta x).
    rewrite mk2_6_11_test_gradient_mapE ePsi.
    exact: (@elliptic_test_restricted_gradient R m k B theta ht).1 x hx.
  have [c [hc hc0]] := hWeak theta ht.
  have hI0 := hS psi.
  rewrite /hPair ePsi in hI0.
  by rewrite -(EFin_inj (measure_integral_unique hc0 hI0)).
apply: le_trans (@hEst a F b phi b_j G S K hNear hBorel hF hQuad hLp hPhi hErr hLim hK hCoord hBound hMatch) _.
by rewrite /K mulrA.
Qed.
End DirichletGradientFromDensity.
