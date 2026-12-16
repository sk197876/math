(** MK2, Lemma 6.11, p. 18. The density of the coefficient
    path on the Sobolev domain is the signed divergence of
    its flux, with the original Lipschitz bound on its partials. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanCoordinateHom InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormMetric LocalUniquenessExample NormDifferentialUP Distributions
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureSubsetIntegral
  SummableRealFunctionUP MeasureAlmostUP MeasureAlmostBasic TotalScalarLpUP
  SymmetricForms EllipticSymbolOperator.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From MK2 Require Import EllipticOperators WeakFluxDivergence.
From MK2 Require Import WeakEllipticFlux SmoothDirichletDensity.
From GT2001 Require Import SobolevLipschitzProduct.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LipschitzDirichletDensity.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation dot := (@euclidean_inner_product R k).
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
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Variables (A : X -> S_m H R^o 2) (Dz : X -> H) (W : 'I_m -> 'I_m -> 'I_k -> X -> R).
Local Notation coeff i j a b := (fun x => elliptic_coefficient (A x) i j a b).
Local Notation entry a b := (fun x => Dz x (e a) b).
Local Notation Q DA := (@mk2_6_11_weak_flux_partial R m k A Dz W DA).
Local Notation density DA := (@mk2_6_11_weak_flux_density R m k (Q DA)).

Local Lemma mk2_6_11_extend_directional_value (f b : X -> R^o) (i : 'I_m) :
  measure_almost_everywhere mu [set x : T | U x /\ exists D,
    has_norm_differential NX NS U f x D /\ b x = D (e i)] ->
  exists D : X -> Hom X R^o, (forall x, D x (e i) = b x) /\
    measure_almost_everywhere mu [set x : T | U x /\ has_norm_differential NX NS U f x (D x)].
Proof.
move=> hAE.
have hChoice x : exists D : Hom X R^o, D (e i) = b x /\
    ((exists E, has_norm_differential NX NS U f x E /\ b x = E (e i)) ->
        has_norm_differential NX NS U f x D).
  case: (pselect (exists E, has_norm_differential NX NS U f x E /\ b x = E (e i)))=> [[D [hd he]]|hNone].
  - by exists D; split=> //.
  exists (@coordinate_hom R m R^o (fun _ => b x)); split; last by move=> h; contradiction.
  rewrite coordinate_homE (bigD1 i) //= /coordinate_basis ffunE eqxx scale1r.
  rewrite big1 ?addr0 // => j hj.
  by rewrite ffunE (negbTE hj) scale0r.
have [D hD] := choice hChoice.
exists D; split; first by move=> x; exact: (hD x).1.
apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ hAE)=> x [hx hE].
by split=> //; exact: (hD x).2 hE.
Qed.

Theorem mk2_6_11_lipschitz_dirichlet_density (S : DD) (B C : R) :
  @mk2_6_2_T_action R m k U hU U A Dz S -> 0 <= B -> 0 <= C ->
  (forall i j a b x, U x -> `|coeff i j a b x| <= B) ->
  (forall i j a b x y, U x -> U y ->
    `|coeff i j a b x-coeff i j a b y| <= C*NX (x-y)) ->
  (forall a b, L (entry a b)) ->
  (forall i a b, L (W i a b) /\ Weak i (entry a b) (W i a b)) ->
  exists DA : 'I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o,
    (forall i j a b x, `|DA i j a b x (e i)| <= C) /\
    (forall i j a b, measure_almost_everywhere mu [set x : T | U x /\
      has_norm_differential NX NS U (coeff i j a b) x (DA i j a b x)]) /\
    (forall j, L (fun x => density DA x j)) /\
    L (fun x => NY (density DA x)) /\
    forall theta : VT, Sub (fun x => dot (tv theta x) (density DA x)) (dv S theta).
Proof.
move=> hAction hB hC hA hLip hG hW.
pose I := ('I_m * 'I_k * 'I_m * 'I_k)%type.
have hEach (ijab : I) : let: (i,j,a,b) := ijab in exists D : X -> Hom X R^o,
    (forall x, `|D x (e i)| <= C) /\
    measure_almost_everywhere mu [set x : T | U x /\
      has_norm_differential NX NS U (coeff i j a b) x (D x)] /\
    L (fun x => coeff i j a b x * entry a b x) /\
    L (fun x => coeff i j a b x * W i a b x+D x (e i) * entry a b x) /\
    Weak i (fun x => coeff i j a b x * entry a b x)
      (fun x => coeff i j a b x * W i a b x+D x (e i) * entry a b x).
  case: ijab=> [[[i j] a] b].
  have [d [_ [hD [hAE hProd]]]] := @gt_7_18_weak_lipschitz_coefficient_product
    R m U hU hUM i (coeff i j a b) B C hB hC (hA i j a b) (hLip i j a b).
  have [D [hV hDae]] := @mk2_6_11_extend_directional_value (coeff i j a b) d i hAE.
  exists D; split; first by move=> x; rewrite hV.
  split=> //.
  have eD : (fun x => coeff i j a b x * W i a b x+D x (e i) * entry a b x) =
      fun x => coeff i j a b x * W i a b x+d x * entry a b x.
    by apply: funext=> x; rewrite hV.
  rewrite eD.
  exact: (hProd _ _ _ _ hp hMass0 hMass (hG a b) (hW i a b).1 (hW i a b).2).
have hSelect (ijab : I) : exists D : X -> Hom X R^o,
    let: (i,j,a,b) := ijab in
    (forall x, `|D x (e i)| <= C) /\
    measure_almost_everywhere mu [set x : T | U x /\
      has_norm_differential NX NS U (coeff i j a b) x (D x)] /\
    L (fun x => coeff i j a b x * entry a b x) /\
    L (fun x => coeff i j a b x * W i a b x+D x (e i) * entry a b x) /\
    Weak i (fun x => coeff i j a b x * entry a b x)
      (fun x => coeff i j a b x * W i a b x+D x (e i) * entry a b x).
  by case: ijab=> [[[i j] a] b]; exact: (hEach (i,j,a,b)).
have [D hD] := choice hSelect.
pose DA i j a b := D (i,j,a,b).
exists DA; split; first by move=> i j a b; exact: (hD (i,j,a,b)).1.
split; first by move=> i j a b; exact: (hD (i,j,a,b)).2.1.
have hFlux := @mk2_6_11_weak_flux_partial_of_products R m k U hU p mass hp hMass0 hMass
    A Dz W DA (fun i j a b => (hD (i,j,a,b)).2.2).
split; first exact: (@mk2_6_11_flux_density_coordinate_lp R m k U p hp (Q DA) (fun i j => (hFlux i j).2.1)).
have hResult := @mk2_6_11_dirichlet_density_of_weak_flux R m k U hU hUM p hp
  A Dz W DA S hAction (fun i j => (hFlux i j).2).
exact hResult.
Qed.
End LipschitzDirichletDensity.
