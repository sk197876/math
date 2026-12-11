(** Giusti (2003), Theorem 10.3, p. 353, (10.10).
    Separate the normal block in the signed coordinate equations,
    differentiate all other flux terms by (10.11), and recover
    each remaining normal-normal weak derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates CoordinateProjection EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureSubsetIntegral
  SummableRealFunctionUP RealSubsetIntegralAgreement TotalScalarLpUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticSymbolOperator EllipticSymbolInverse.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryNormalBlock BoundaryNormalFluxIdentity BoundaryMixedFluxProduct BoundaryNormalWeakDerivative
  BoundaryDivergenceLoad.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalEquation.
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
Local Notation v := (@coordinate_basis R k).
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
Variables (A : X -> S_m H R^o 2) (u : X -> Y) (G : X -> H).
Variable V : 'I_n -> 'I_n.+1 -> 'I_k -> X -> R.
Local Notation GN x := (G x (e ord0)).
Local Notation S x := (elliptic_symbol_hom (A x) (e ord0)).
Local Notation F x := (S x (GN x)).
Local Notation a x i j l b := (elliptic_coefficient (A x) i j l b).
Local Notation g l b := (fun x : X => G x (e l) b).
Local Notation g0 b := (fun x : X => u x b).
Local Notation tflux i j l b := (fun x : X => a x i j l b*g l b x).

Local Lemma giusti_10_3_normal_flux_coordinates x j :
  F x j = \sum_(b < k) tflux ord0 j ord0 b x.
Proof.
by rewrite elliptic_symbol_homE giusti_10_3_normal_symbol_coordinates.
Qed.

Theorem giusti_10_3_recover_normal_from_weak_equation (load : X -> Y) (c M L : R) :
  0 < c -> 0 <= M -> 0 <= L ->
  (forall x, U x -> (norm (A x) <= M%:E)%E) ->
  (forall x, U x -> is_strong_ellipticity_bound (A x) c) ->
  (forall x y, U x -> U y ->
    (norm (A x-A y)%R <= (L*NX (x-y))%:E)%E) ->
  (forall l b, LP (g l b) /\ Weak l (g0 b) (g l b)) ->
  (forall s l b, LP (V s l b) /\ Weak (lift ord0 s) (g l b) (V s l b)) ->
  (forall j, LP (fun x => load x j)) ->
  (forall j (theta : DT), exists q : R, Sub (fun x => load x j*tv theta x) q /\
    Sub (fun x => \sum_(i < n.+1) \sum_(l < n.+1) \sum_(b < k)
      tflux i j l b x*deriv i theta x) (-q)) ->
  exists W : 'I_k -> X -> R, forall j, LP (W j) /\ Weak ord0 (g ord0 j) (W j).
Proof.
move=> hc hM hL hA hStrong hLip hG hV hData hEq.
pose I := [the finType of (('I_n * 'I_k) + ('I_n * 'I_n.+1 * 'I_k))%type].
pose row (q : I) := match q with inl _ => ord0 | inr (s,_,_) => lift ord0 s end.
pose column (q : I) := match q with inl (s,_) => lift ord0 s | inr (_,l,_) => l end.
pose entry (q : I) := match q with inl (_,b) => b | inr (_,_,b) => b end.
pose other j (q : I) := tflux (row q) j (column q) (entry q).
have hKnown j (q : I) : exists d : X -> R,
    LP d /\ Weak (row q) (other j q) d.
  have hIndex : row q <> ord0 \/ column q <> ord0.
    case: q=> [[s b]|[[s l] b]].
    - right=> h; change (lift ord0 s = ord0) in h.
      by move: (lift_eqF ord0 s); rewrite h eqxx.
    left=> h; change (lift ord0 s = ord0) in h.
    by move: (lift_eqF ord0 s); rewrite h eqxx.
  have [d [_ [_ [_ [hDlp hWeak]]]]] := @giusti_10_3_mixed_flux_product R n k U hU hUM
    p mass hp hMass0 hMass u G V A M L hM hL hA hLip hG hV (row q) j (column q) (entry q) hIndex.
  by eexists; split; [exact hDlp | exact hWeak].
have hChoice j : exists f : I -> X -> R, forall q,
    LP (f q) /\ Weak (row q) (other j q) (f q).
  have [f hf] := choice (hKnown j).
  by exists f.
have [V1 hV1] := choice hChoice.
pose Z x := [ffun j : 'I_k => load x j-\sum_(q : I) V1 j q x].
apply: (@giusti_10_3_normal_weak_derivative_of_flux R n k U hU hUM p mass hp hMass0 hMass
  A (fun x => GN x) Z c M L hc hL hA hStrong hLip (fun j => (hG ord0 j).1)).
move=> j.
have hFj : LP (fun x => F x j).
  have eF : (fun x => F x j) = fun x => \sum_(b < k) tflux ord0 j ord0 b x.
    by apply: funext=> x; rewrite giusti_10_3_normal_flux_coordinates.
  rewrite eF.
  apply: (@giusti_10_3_finite_scalar_lp_sum R T mu hMu p hp [the finType of 'I_k])=> b.
  exact: (@giusti_10_3_flux_term_lp R n k U hU hUM p mass hp hMass0 hMass G A M L hM hL hA hLip
    ord0 j ord0 b (hG ord0 b).1).
split; first exact: hFj.
have eZ : (fun x => Z x j) = fun x => load x j-\sum_(q : I) V1 j q x.
  by apply: funext=> x; rewrite /Z ffunE.
rewrite eZ.
apply: (@giusti_10_3_normal_flux_weak_partial R n.+1 U hU hUM p mass hp hMass0 hMass
  ord0 I row (fun x => F x j) (fun x => load x j) (other j) (V1 j)
  hFj (hData j) (hV1 j))=> theta.
have [r [hLoad hSum]] := hEq j theta.
exists r; split=> //.
apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ hSum)=> x hx.
rewrite giusti_10_3_normal_flux_coordinates mulr_suml big_sumType /= /other /row /column /entry.
rewrite [LHS]big_ord_recl [in LHS]big_ord_recl /= -addrA.
rewrite !pair_bigA.
congr (_ + (_ + _)); apply: eq_bigr.
- by move=> [s b] _.
by move=> [[s l] b] _.
Qed.
(** The data of (10.4) enter separately as f and g. The
    derivative of f supplies the signed density in (10.10). *)
Theorem giusti_10_3_normal_from_divergence_problem (c M L : R)
    (fi dfi : 'I_n.+1 -> X -> Y) (gvol : X -> Y) :
  0 < c -> 0 <= M -> 0 <= L ->
  (forall x, U x -> (norm (A x) <= M%:E)%E) ->
  (forall x, U x -> is_strong_ellipticity_bound (A x) c) ->
  (forall x y, U x -> U y ->
    (norm (A x-A y)%R <= (L*NX (x-y))%:E)%E) ->
  (forall l b, LP (g l b) /\ Weak l (fun x => u x b) (g l b)) ->
  (forall s l b, LP (V s l b) /\ Weak (lift ord0 s) (g l b) (V s l b)) ->
  (forall j, LP (fun x => gvol x j)) ->
  (forall i j, LP (fun x => dfi i x j) /\ Weak i (fun x => fi i x j) (fun x => dfi i x j)) ->
  (forall j (theta : DT), exists q : R,
    Sub (fun x => \sum_(i < n.+1) \sum_(l < n.+1) \sum_(b < k)
      a x i j l b*g l b x*deriv i theta x) q /\
    Sub (fun x => (\sum_(i < n.+1) fi i x j*deriv i theta x)+gvol x j*tv theta x) q) ->
  exists W : 'I_k -> X -> R, forall j, LP (W j) /\ Weak ord0 (g ord0 j) (W j).
Proof.
move=> hc hM hL hA hStrong hLip hG hV hg hdf hEq.
pose load x := [ffun j : 'I_k => (\sum_(i < n.+1) dfi i x j)-gvol x j].
have hLoad j := @giusti_10_3_differentiated_divergence_load R n.+1 U hU hUM p hp
  (fun i x => fi i x j) (fun i x => dfi i x j) (fun x => gvol x j) (hg j) (fun i => hdf i j).
have he j : (fun x => load x j) = fun x => (\sum_(i < n.+1) dfi i x j)-gvol x j.
  by apply: funext=> x; rewrite /load ffunE.
apply: (@giusti_10_3_recover_normal_from_weak_equation load c M L hc hM hL hA hStrong hLip hG hV).
- by move=> j; rewrite he; exact: (hLoad j).1.
move=> j theta.
have [q [hLhs hRhs]] := hEq j theta.
exists (-q); split; last by rewrite opprK.
have hSigned := (hLoad j).2 theta q hRhs.
apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ hSigned)=> x hx.
by rewrite /load ffunE.
Qed.
End BoundaryNormalEquation.
