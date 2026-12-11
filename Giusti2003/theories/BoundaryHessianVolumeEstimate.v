(** Giusti (2003), Theorem 10.3, (10.12). Apply the bound for
    the inverse normal block to the completed weak Hessian and
    the differentiated coordinate equation. *)
From mathcomp Require Import finmap all_boot all_order all_algebra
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
From Federer Require Import CurrentMapDifferential MeasureIntegralUP EllipticSystemForms.
From GT2001 Require Import SobolevMixedWeakDerivative.
From Giusti2003 Require Import BoundaryNormalEquation.
From Giusti2003 Require Import BoundaryVolumeCoordinateEquation BoundaryHessianNormalVolume
  BoundaryHessianMixedMoment BoundaryNormalSymbolMoment.
From Giusti2003 Require Import BoundaryStrongEquation BoundaryNormalSecondEstimate.
From Federer Require Import TotalScalarLpUP RealMetricBackground BorelFunctionUP
  EuclideanHomInnerCharts MeasurableFunctionUP RadialHolderExtensionPolar AdmissibleDeformationRectifiableRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianVolumeEstimate.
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
Variable mass : R.
Hypotheses (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation p := (2 : R).
Local Notation LP := (total_scalar_lp mu p%:E).
Variables (A : X -> S_m H R^o 2) (gvol : X -> Y) (u : X -> Y) (G : X -> H).
Variable V : 'I_n -> 'I_n.+1 -> 'I_k -> X -> R.
Local Notation d S f := (@current_map_differential R n.+1 k S f).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation g l b := (fun x : X => G x (e l) b).
Local Notation g0 b := (fun x : X => u x b).
Local Notation rhs := (fun x => -gvol x).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation RT := (real_line_metric R).
Local Notation B0 W := (fun i l x => [ffun j : 'I_k => W i l j x]).
Local Notation QT W := (@giusti_10_3_tangential_second_square R T n k (B0 W)).
Local Notation Dcount := (((n.+1*n.+1*k)%N)%:R : R).
Local Notation Wcount := (((n*k+n*n.+1*k)%N)%:R : R).

Theorem giusti_10_3_boundary_volume_hessian_estimate (c M L a b t : R) :
  0 < c -> 0 <= M -> 0 <= L ->
  (forall x, U x -> (norm (A x) <= M%:E)%E) ->
  (forall x, U x -> is_strong_ellipticity_bound (A x) c) ->
  (forall x y, U x -> U y ->
    (norm (A x-A y)%R <= (L*NX (x-y))%:E)%E) ->
  (forall p q, is_borel_function (fun x : T => (elliptic_form_value (A x) p q : RT))) ->
  (forall l b, LP (g l b) /\ Weak l (g0 b) (g l b)) ->
  (forall s l b, LP (V s l b) /\ Weak (lift ord0 s) (g l b) (V s l b)) ->
  (forall j, LP (fun x => rhs x j)) ->
  (forall phi, is_elliptic_system_test U phi -> exists s : R,
    I (fun x => elliptic_form_value (A x) (G x) (d U phi x)) s /\
    I (fun x => dot (gvol x) (phi x)) s) ->
  I (fun x => (NY (gvol x))^+2) a -> I (fun x => (NH (G x))^+2) b ->
  I (fun x => \sum_(s < n) \sum_(l < n.+1) \sum_(j < k) (V s l j x)^+2) t ->
  exists W : 'I_n.+1 -> 'I_n.+1 -> 'I_k -> X -> R,
    (forall i l j, LP (W i l j) /\ Weak i (g l j) (W i l j)) /\
    (forall s l j, W (lift ord0 s) l j = V s l j) /\
    (forall s j, W ord0 (lift ord0 s) j = V s ord0 j) /\
    exists q r, I (QT W) q /\ 0 <= q <= 2*t /\
      I (fun x => (NY ((B0 W) ord0 ord0 x))^+2) r /\
      0 <= r <= (c^-1)^+2*(3*(k%:R)^+2*(a+(Dcount*L)^+2*b+(Wcount*M)^+2*(2*t))).
Proof.
move=> hc hM hL hA hStrong hLip hAB hG hV hF hTest ha hb hT.
have hp : (1:R) < p by rewrite ltr1n.
have [W [hW [hTan hMixed]]] := @giusti_10_3_complete_weak_hessian_volume R n k U hU hUM p mass hp hMass0 hMass
  A gvol u G V c M L hc hM hL hA hStrong hLip hG hV hF hTest.
have hpure := @giusti_10_3_coordinate_volume_equation R n.+1 k U hU hUM A G gvol hTest.
have hEq j theta :
    exists z : R, Sub (fun x => rhs x j*tv theta x) z /\
    Sub (fun x => \sum_(i < n.+1) \sum_(l < n.+1) \sum_(b < k)
      elliptic_coefficient (A x) i j l b*g l b x*deriv i theta x) (-z).
  have [z [hz h0]] := hpure j theta.
  have eN : (fun x => rhs x j*tv theta x) = fun x => (-gvol x j)*tv theta x.
    by apply: funext=> x; rewrite ffunE.
  by exists z; rewrite eN.
have [DA [hDA [_ hStrongEq]]] := @giusti_10_10_strong_equation_of_weak_derivatives R n k U hU hUM p mass
  hp hMass0 hMass A rhs G W M L hM hL hA hLip (fun l j => (hG l j).1) hW hEq.
pose correct x := [ffun j : 'I_k => rhs x j-\sum_(i < n.+1) \sum_(l < n.+1) \sum_(z < k)
  DA j (i,l,z) x*G x (e l) z].
have hCoordinate : measure_almost_everywhere mu
    [set x : T | forall j, (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(z < k)
      elliptic_coefficient (A x) i j l z*((B0 W) i l x) z) = correct x j].
  apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ hStrongEq)=> x hx j.
  have h := hx j.
  change ((\sum_(q : ('I_n.+1 * 'I_n.+1 * 'I_k)%type)
      elliptic_coefficient (A x) q.1.1 j q.1.2 q.2*W q.1.1 q.1.2 q.2 x) =
    rhs x j-(\sum_(q : ('I_n.+1 * 'I_n.+1 * 'I_k)%type)
      DA j q x*G x (e q.1.2) q.2)) in h.
  have eSum (f : 'I_n.+1 -> 'I_n.+1 -> 'I_k -> R) :
      (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(z < k) f i l z) =
      \sum_(q : ('I_n.+1 * 'I_n.+1 * 'I_k)%type) f q.1.1 q.1.2 q.2.
    by rewrite pair_bigA pair_bigA.
  rewrite /correct ffunE.
  have eL : (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(z < k)
      elliptic_coefficient (A x) i j l z*((B0 W) i l x) z) =
    (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(z < k)
      elliptic_coefficient (A x) i j l z*W i l z x).
    apply: eq_bigr=> i _; apply: eq_bigr=> l _; apply: eq_bigr=> z _.
    by rewrite ffunE.
  rewrite eL (eSum (fun i l z => elliptic_coefficient (A x) i j l z*W i l z x)).
  rewrite (eSum (fun i l z => DA j (i,l,z) x*G x (e l) z)).
  have eEta :
      (\sum_(q : ('I_n.+1 * 'I_n.+1 * 'I_k)%type)
        DA j (q.1.1,q.1.2,q.2) x*G x (e q.1.2) q.2) =
      (\sum_(q : ('I_n.+1 * 'I_n.+1 * 'I_k)%type)
        DA j q x*G x (e q.1.2) q.2).
    by apply: eq_bigr=> q _; case: q=> [[i l] z].
  by rewrite eEta.
have hB0 j : is_measure_measurable_function mu (total_scalar_function (fun x => ((B0 W) ord0 ord0 x) j)).
  have eN : (fun x => ((B0 W) ord0 ord0 x) j) = W ord0 ord0 j by apply: funext=> x; rewrite ffunE.
  by rewrite eN; exact: (hW ord0 ord0 j).1.2.1.
have [hNormalM hRhsM] := @giusti_10_3_measurable_normal_block R n k U A hAB (B0 W) correct hB0 hCoordinate.
have hLocal := @measure_restrict_almost_everywhere_set R T Leb (@euclidean_lebesgue_is_measure R n.+1) U.
have hBoth := @measure_almost_everywhere_and R T mu hMu _ _ hLocal hCoordinate.
have hSome : measure_almost_everywhere mu [set x : T |
    (norm (A x) <= M%:E)%E /\ is_strong_ellipticity_bound (A x) c /\
    (forall i j l z, `|DA j (i,l,z) x| <= L) /\
    forall j, (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(z < k)
      elliptic_coefficient (A x) i j l z*((B0 W) i l x) z) = correct x j].
  apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ hBoth)=> x [hx hId].
  exact: (conj (@hA x hx) (conj (@hStrong x hx) (conj (fun i j l z => hDA j (i,l,z) x) hId))).
have hTan' s l j x : (B0 W) (lift ord0 s) l x j = V s l j x.
  by rewrite ffunE hTan.
have hMixed' s j x : (B0 W) ord0 (lift ord0 s) x j = V s ord0 j x.
  by rewrite ffunE hMixed.
have [q [hq hQ]] := @giusti_10_3_expand_tangential_hessian_moment R T n k mu hMu (B0 W) V t
  hTan' hMixed' (fun s j => (hV s ord0 j).1) hT.
have ha' : I (fun x => (NY (rhs x))^+2) a.
  have eA : (fun x => (NY (rhs x))^+2) = fun x => (NY (gvol x))^+2.
    by apply: funext=> x; rewrite inner_normN.
  by rewrite eA.
have [v [hv /andP[hv0 hvB]]] :=
  @giusti_10_3_normal_second_square_estimate R T n k mu hMu A (B0 W) rhs G DA
    c M L a b q hM hL hSome hNormalM hRhsM ha' hb hq.
exists W; split=> //; split=> //; split=> //.
exists q,v; split=> //; split=> //; split=> //.
rewrite hv0.
apply: le_trans hvB _.
apply: ler_wpM2l; first exact: sqr_ge0.
apply: (@ler_wpM2l R (3*(k%:R)^+2) (mulr_ge0 (ler0n R 3) (sqr_ge0 _))).
apply: lerD (lexx _) _.
exact (@ler_wpM2l R ((Wcount*M)^+2) (sqr_ge0 _) _ _ (andP hQ).2).
Qed.
End BoundaryHessianVolumeEstimate.
