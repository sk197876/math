(** Giusti (2003), pp. 352–353, (10.10).
    The coefficient-weighted second partials satisfy the
    original strong equation with the derivative-of-coefficient
    term subtracted from the signed load. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormMetric LocalUniquenessExample NormDifferentialUP Distributions
  DistributionIteratedDerivative SymmetricMonomialTuples EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP RealSubsetIntegralAgreement TotalScalarLpUP
  SymmetricForms SymmetricOperatorNorm EllipticSymbolOperator.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryMixedFluxProduct BoundaryStrongFluxIdentity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryStrongEquation.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hm := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation e := (@coordinate_basis R n.+1).
Local Notation norm := (symmetric_operator_norm GH.1 NS).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation deriv i theta := (tv (Q (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)) theta)).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation LP := (total_scalar_lp mu p%:E).
Variables (A : X -> S_m H R^o 2) (load : X -> Y) (G : X -> H).
Variable W : 'I_n.+1 -> 'I_n.+1 -> 'I_k -> X -> R.
Local Notation a x i j l b := (elliptic_coefficient (A x) i j l b).
Local Notation g l b := (fun x : X => G x (e l) b).
Local Notation I := [the finType of ('I_n.+1 * 'I_n.+1 * 'I_k)%type].
Local Notation part q := (q.1.1).
Local Notation coord q := (q.1.2).
Local Notation entry q := (q.2).
Local Notation coeff j q := (fun x : X => a x (part q) j (coord q) (entry q)).
Local Notation tflux j q := (fun x : X => coeff j q x*g (coord q) (entry q) x).
Local Notation second q := (W (part q) (coord q) (entry q)).
Local Notation dtflux d j q := (fun x : X => coeff j q x*second q x+d j q x*g (coord q) (entry q) x).
Local Notation under_d2 j x := (\sum_(q : I) coeff j q x*second q x).
Local Notation coeff_error d j x := (\sum_(q : I) d j q x*g (coord q) (entry q) x).

Theorem giusti_10_10_strong_equation_of_weak_derivatives (M L : R) :
  0 <= M -> 0 <= L ->
  (forall x, U x -> (norm (A x) <= M%:E)%E) ->
  (forall x y, U x -> U y ->
    (norm (A x-A y)%R <= (L*NX (x-y))%:E)%E) ->
  (forall l b, LP (g l b)) ->
  (forall i l b, LP (W i l b) /\ Weak i (g l b) (W i l b)) ->
  (forall j (theta : DT), exists r : R, Sub (fun x => load x j*tv theta x) r /\
    Sub (fun x => \sum_(i < n.+1) \sum_(l < n.+1) \sum_(b < k)
      a x i j l b*g l b x*deriv i theta x) (-r)) ->
  exists d : 'I_k -> I -> X -> R,
    (forall j q x, `|d j q x| <= L) /\
    (forall j q, measure_almost_everywhere mu [set x : T | U x /\ exists B,
      has_norm_differential NX NS U (coeff j q) x B /\ d j q x = B (e (part q))]) /\
    measure_almost_everywhere mu [set x : T | forall j, under_d2 j x = load x j-coeff_error d j x].
Proof.
move=> hM hL hA hVar hG hW hEq.
have hEach j (q : I) : exists d : X -> R,
    (forall x, `|d x| <= L) /\
    measure_almost_everywhere mu [set x : T | U x /\ exists B,
      has_norm_differential NX NS U (coeff j q) x B /\ d x = B (e (part q))] /\
    Weak (part q) (tflux j q)
      (fun x => coeff j q x*second q x+d x*g (coord q) (entry q) x).
  have [d [hB [hR [_ [_ hP]]]]] := @giusti_10_10_flux_product R n k U hU hUM p mass hp hMass0 hMass
    G A M L hM hL hA hVar (part q) j (coord q) (entry q) (second q)
    (hG (coord q) (entry q)) (hW (part q) (coord q) (entry q)).1 (hW (part q) (coord q) (entry q)).2.
  by exists d; split=> //.
have hGroup j : exists d : I -> X -> R, forall q,
    (forall x, `|d q x| <= L) /\
    measure_almost_everywhere mu [set x : T | U x /\ exists B,
      has_norm_differential NX NS U (coeff j q) x B /\ d q x = B (e (part q))] /\
    Weak (part q) (tflux j q)
      (fun x => coeff j q x*second q x+d q x*g (coord q) (entry q) x).
  have [d hd] := choice (hEach j); by exists d.
have [d hD] := choice hGroup.
exists d; split; first by move=> j q; exact: (hD j q).1.
split; first by move=> j q; exact: (hD j q).2.1.
have hFlux j : measure_almost_everywhere mu [set x : T | \sum_(q : I) dtflux d j q x = load x j].
  apply: (@giusti_10_10_signed_flux_density R n.+1 U hU hUM I (fun q => part q)
    (fun q => tflux j q) (fun q => dtflux d j q) (fun x => load x j) (fun q => (hD j q).2.2))=> theta.
  have [r [hr hs]] := hEq j theta.
  exists r; split=> //.
  apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ hs)=> x hx.
  by rewrite !pair_bigA.
have hAll := @measure_almost_everywhere_countable R T 'I_k mu hMu setT
  (fun j => [set x : T | \sum_(q : I) dtflux d j q x = load x j])
  (@countableP _ setT) (fun j _ => hFlux j).
apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ hAll)=> x hx j.
have h := hx j Logic.I.
change ((\sum_(q : I) dtflux d j q x) = load x j) in h.
rewrite big_split in h.
have he := congr1 (fun z : R => z-coeff_error d j x) h.
by rewrite addrK in he.
Qed.
End BoundaryStrongEquation.
