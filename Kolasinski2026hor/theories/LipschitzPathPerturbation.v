(** MK2, Lemma 6.11, p. 18, (3). Apply the coordinate
    perturbation estimate to the signed Lp densities of the
    original Lipschitz coefficient path and the Laplacian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanRankOneInner EuclideanHomInnerCharts
  InnerProductUP SphereIntegralParametric InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP Distributions NormRegularity NormClassOneUP NormRegularityOperations NormClassOneLinear
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureSubsetIntegral
  SummableRealFunctionUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableTotalBasic
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticSymbolOperator.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevGradientLength.
From MK2 Require Import EllipticOperators Ellipticity CoefficientPath WeakFluxDivergence
  WeakEllipticFlux SmoothDirichletDensity LipschitzDirichletDensity DirichletPerturbationEstimate.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LipschitzPathPerturbation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation SS := (real_norm_metric_space GS).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation standard := (@mk2_6_5_laplacian_form R m k).
Local Notation norm := (symmetric_operator_norm GH.1 NS).
Local Notation coeff := (@elliptic_coefficient R m k).
Local Notation r1 i j := (@euclidean_rank_one_hom R m k (e i) (v j)).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Local Notation VT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation dv := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Variables (A : X -> S_m H R^o 2) (Dz : X -> H) (W : 'I_m -> 'I_m -> 'I_k -> X -> R).
Local Notation entry a b := (fun x => Dz x (e a) b).
Local Notation standard_field := (fun _ : X => standard).
Local Notation DA0 := (fun (_ : 'I_m) (_ : 'I_k) (_ : 'I_m) (_ : 'I_k) (_ : X) => (0 : Hom X R^o)).
Local Notation Q0 := (@mk2_6_11_weak_flux_partial R m k standard_field Dz W DA0).
Local Notation S0 := (@mk2_6_11_weak_flux_density R m k Q0).

Local Lemma mk2_6_11_laplacian_coefficient_bound i j a b :
  `|coeff standard i j a b| <= 1.
Proof.
rewrite /elliptic_coefficient mk2_6_5_laplacian_form_value.
change (`|@euclidean_hom_inner_product R m k (r1 i j) (r1 a b)| <= 1).
have h := @inner_cauchy R H (@euclidean_hom_inner_product R m k) hH (r1 i j) (r1 a b).
by rewrite !rank_one_norm !coordinate_basis_inner_norm !mul1r in h.
Qed.

Local Lemma mk2_6_11_laplacian_flux :
  (forall a b, L (entry a b)) ->
  (forall i a b, L (W i a b) /\ Weak i (entry a b) (W i a b)) ->
  forall i j, L (Q0 i j) /\
    Weak i (fun x => elliptic_form_value standard (r1 i j) (Dz x)) (Q0 i j).
Proof.
move=> hG hW.
have hSmooth i j a b :
    norm_class_all_orders GX GS U (fun _ : X => coeff standard i j a b) /\
    is_norm_class_one_field NX NS U (fun _ : X => coeff standard i j a b) (DA0 i j a b) /\
    (forall x : X, `|coeff standard i j a b| <= 1) /\
    (forall x : X, `|DA0 i j a b x (e i)| <= 0) /\
    is_measure_measurable_function mu (total_scalar_function (fun _ => coeff standard i j a b)) /\
    is_measure_measurable_function mu (total_scalar_function (fun x => DA0 i j a b x (e i))).
  split; first by move=> r; apply: norm_class_constant.
  split; first exact: (@norm_class_one_constant_field R X R^o NX NS GX GS U _ hU).
  split; first by move=> x; exact: mk2_6_11_laplacian_coefficient_bound.
  split; first by move=> x; rewrite hom_zeroE normr0 lexx.
  split; first exact: (@measurable_total_constant R T SS mu hMu _).
  have e0 : (fun x => DA0 i j a b x (e i)) = (fun _ => 0).
    by apply: funext=> x; rewrite hom_zeroE.
  rewrite e0; exact: (@measurable_total_constant R T SS mu hMu 0).
have hQ0 := @mk2_6_11_smooth_weak_flux_partial R m k U hU hUM p mass hp hMass0 hMass
  standard_field Dz W DA0 1 0 ler01 (lexx _) hSmooth hG hW.
by move=> i j; exact: (hQ0 i j).2.
Qed.

Variable t : R.
Local Notation At := (@mk2_6_11_path_coefficient R m k A t).
Local Notation Q DA := (@mk2_6_11_weak_flux_partial R m k At Dz W DA).
Local Notation St DA := (@mk2_6_11_weak_flux_density R m k (Q DA)).
Local Notation dimension_factor := ((k * m * m * k)%:R : R).

Theorem mk2_6_11_lipschitz_path_perturbation (Sbase S : DD) (a0 : X) (r epsilon Lambda : R)
    (w g : X -> R) :
  @mk2_6_2_T_action R m k U hU U standard_field Dz Sbase ->
  @mk2_6_2_T_action R m k U hU U At Dz S ->
  0 <= t <= 1 -> 0 <= epsilon -> 0 <= Lambda -> U a0 -> 0 <= r ->
  (forall x, U x -> NX (x-a0) <= r) ->
  (forall x y, U x -> U y -> (norm (A x-A y)%R <= (Lambda*NX (x-y))%R%:E)%E) ->
  (forall a b, L (entry a b)) ->
  (forall i a b, L (W i a b) /\ Weak i (entry a b) (W i a b)) ->
  L w -> L g -> (forall x, 0 <= w x) -> (forall x, 0 <= g x) ->
  measure_almost_everywhere mu [set x : T |
    (norm (A x-standard)%R <= epsilon%:E)%E /\
    (forall a b, `|Dz x (e a) b| <= g x) /\
    (forall i a b, `|W i a b x| <= w x)] ->
  exists DA : 'I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o,
    L (fun x => NY (S0 x)) /\
    (forall theta : VT, Sub (fun x => dot (tv theta x) (S0 x)) (dv Sbase theta)) /\
    L (fun x => NY (St DA x)) /\
    (forall theta : VT, Sub (fun x => dot (tv theta x) (St DA x)) (dv S theta)) /\
    L (fun x => NY (S0 x-St DA x)) /\
    N (fun x => NY (S0 x-St DA x)) <= dimension_factor*(epsilon*N w+Lambda*N g).
Proof.
move=> hSbase hS ht he hLambda ha0 hr hRad hAl hG hW hw hg hw0 hg0 hBounds.
have hLip i j a b x y hx hy :=
  @mk2_6_11_path_entry_lipschitz_bound R m k A t x y Lambda ht (hAl _ _ hx hy) i j a b.
pose I := [the finType of ('I_m * 'I_k * 'I_m * 'I_k)%type].
pose amp (ijab : I) := let: (i,j,a,b) := ijab in `|coeff (At a0) i j a b|.
pose B := (\sum_(ijab : I) amp ijab)+Lambda*r.
have hAmp (ijab : I) : 0 <= amp ijab by case: ijab=> [[[i j] a] b]; exact: normr_ge0.
have hB : 0 <= B by rewrite /B addr_ge0 ?sumr_ge0 ?mulr_ge0.
have hAb i j a b x (hx : U x) : `|coeff (At x) i j a b| <= B.
  have h0 : `|coeff (At a0) i j a b| <= \sum_(ijab : I) amp ijab.
    rewrite (bigD1 (i,j,a,b)) //= lerDl.
    exact: sumr_ge0 (fun u _ => hAmp u).
  have hN := ler_normD (coeff (At x) i j a b-coeff (At a0) i j a b) (coeff (At a0) i j a b).
  rewrite subrK in hN.
  apply: le_trans hN _.
  rewrite /B [(\sum_(ijab : I) amp ijab)+Lambda*r]addrC.
  exact: (lerD (le_trans (@hLip i j a b x a0 hx ha0) (ler_wpM2l hLambda (hRad _ hx))) h0).
have [DA [hDer [_ [hTcoord [hTlen hTtest]]]]] := @mk2_6_11_lipschitz_dirichlet_density
  R m k U hU hUM p mass hp hMass0 hMass At Dz W S B Lambda hS hB hLambda hAb hLip hG hW.
have hQ0 := mk2_6_11_laplacian_flux hG hW.
have h0coord := @mk2_6_11_flux_density_coordinate_lp R m k U p hp Q0 (fun i j => (hQ0 i j).1).
have [hS0 hTest0] := @mk2_6_11_dirichlet_density_of_weak_flux R m k U hU hUM p hp
  standard_field Dz W DA0 Sbase hSbase hQ0.
have hDiff : L (fun x => NY (S0 x-St DA x)).
  apply: (@gt_sobolev_gradient_length_lp R T k mu hMu p (ltW hp))=> j.
  have eF : (fun x => (S0 x-St DA x) j) = (fun x => S0 x j-St DA x j).
    by apply: funext=> x; rewrite !ffunE.
  rewrite eF.
  exact: (@total_scalar_lp_subtract R T mu hMu p%:E _ _ (h0coord j) (hTcoord j)).
have hAE : measure_almost_everywhere mu [set x : T |
    (norm (A x-standard)%R <= epsilon%:E)%E /\
    (forall i j a b, `|DA i j a b x (e i)| <= Lambda) /\
    (forall a b, `|Dz x (e a) b| <= g x) /\
    (forall i a b, `|W i a b x| <= w x)].
  apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ hBounds).
  by move=> x [hA [hG0 hW0]]; split=> //; split=> //.
have [hL hEst] := @mk2_6_11_path_perturbation_estimate R m k A Dz W DA t mu hMu p
  epsilon Lambda w g ht he hLambda hw hg hw0 hg0 hDiff.2.1 hAE.
exists DA; exact: (conj hS0 (conj hTest0 (conj hTlen (conj hTtest (conj hL hEst))))).
Qed.
End LipschitzPathPerturbation.
