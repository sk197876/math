(** Federer (1969), 5.2.3, pp. 536–537: the cutoff energy
    estimate with nonhomogeneous data, before the slope bound
    tends to the reciprocal of the gap between the balls. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric
  InnerNormInequalities HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanLebesgueDimensions RealNormUP
  SymmetricForms SymmetricOperatorNorm CurrentMapDifferential
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralComparison
  MeasureIntegralUniqueness MeasureRestriction RealSubsetIntegralGraph TotalScalarCutoff
  RealTotalCharacteristicBounds
  PartialFunctionUP PartialFunctionBasic PartialSmoothingConvolutionUP
  SummableRealFunctionUP SummableRealArithmetic EllipticL2 EllipticL2PairingBound
  EllipticSystemForms EllipticWeakCutoffEnergy EllipticWeakSourceSplit
  EllipticEnergyEstimates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeakCutoffBound.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation J := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Variable U : set X.
Local Notation S := [set x : T | U x].
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation nu := (measure_restrict mu S).
Local Notation D := (@current_map_differential R m k U).
Variable A : X -> S_m H R^o 2.
Variable lambda c M : R.
Variables (Omega : partial_function T H) (chi : partial_function T Y).
Variable f : X -> Y.
Variable phi : X -> R.
Variable P : X -> H.
Local Notation F := (fun x => phi x *: f x).
Local Notation G := (fun x => phi x ^+ 2 *: f x).

(** Source for [elliptic_weak_cutoff_error_bound]: the first
    term of the energy bound on p. 536 in Federer 5.2.3.
    Its integral is bounded using the coefficient norm and
    the original outer-ball norm of the solution. *)
Lemma elliptic_weak_cutoff_error_bound (C : set T) (L p q : R) :
  C `<=` S -> 0 <= M -> 0 <= L ->
  (forall x, U x -> (symmetric_operator_norm GH.1
    (fun a : R^o => (`|a|)%R) (A x) <= M%:E)%E) ->
  (forall x : T, C x -> NH (P x) <= L * NY (f x)) ->
  (forall x : T, ~ C x -> P x = 0) ->
  is_measure_subset_integral mu C (real_total_integrand (fun x => NY (f x)^+2)) (p^+2)%:E ->
  is_elliptic_energy U A P P q -> q <= M * (L * p)^+2.
Proof.
move=> hCS hM hL hA hP hOff hp hq.
pose hm := euclidean_lebesgue_is_measure R m.
pose q0 (x : T) := elliptic_form_value (A x) (P x) (P x).
pose f0 (x : T) := NY (f x)^+2.
have hCut E j a : is_measure_subset_integral mu E (real_total_integrand j) a%:E ->
    is_measure_integral mu (real_total_integrand (total_scalar_cutoff E j)) a%:E.
  exact: (@real_subset_integral_total R T mu E j (total_scalar_cutoff E j) a%:E
     (fun x hx => total_scalar_cutoff_on j hx) (fun x hx => total_scalar_cutoff_off j hx)).1.
have hLeft := @hCut S q0 q hq.
have hRight := real_total_integral_scale hm (M * L ^+ 2) (@hCut C f0 _ hp).
have hPoint (x : T) : total_scalar_cutoff S q0 x <=
    M * L ^+ 2 * total_scalar_cutoff C f0 x.
  case: (pselect (C x))=> hx.
  - have hxU : S x := @hCS x hx.
    rewrite (total_scalar_cutoff_on q0 hxU) (total_scalar_cutoff_on f0 hx).
    have hn := inner_norm_nonnegative hH (P x).
    have hb := mulr_ge0 hL (inner_norm_nonnegative hY (f x)).
    have hSqr : NH (P x)^+2 <= (L * NY (f x))^+2.
      by rewrite (ler_sqr hn hb); exact: hP x hx.
    have hNorm := @elliptic_form_value_bound R H NH GH (A x) M (hA x hxU) (P x) (P x).
    have hNorm0 := le_trans (ler_norm _) hNorm.
    rewrite -mulrA -expr2 in hNorm0.
    have hUp := ler_wpM2l hM hSqr.
    rewrite exprMn (mulrA M (L^+2) (NY (f x)^+2)) in hUp.
    exact: le_trans hNorm0 hUp.
  rewrite (total_scalar_cutoff_off f0 hx) mulr0.
  case: (pselect (S x))=> hxU; last by rewrite (total_scalar_cutoff_off q0 hxU).
  rewrite (total_scalar_cutoff_on q0 hxU) /q0 (hOff x hx)
    (bil0l (elliptic_form_symmetric_bilinear _).1).
  exact: lexx.
have h := @measure_integral_monotone R T mu hm _ _ _ _ hLeft hRight
  (@real_total_pointwise_order_almost R T mu hm _ _ hPoint).
rewrite lee_fin in h.
have hE : M * (L * p)^+2 = (M * L^+2) * p^+2 by rewrite exprMn; ring.
rewrite hE; exact h.
Qed.

(** Source for [elliptic_weak_cutoff_gradient_bound]: the
    cutoff expansion at the end of Federer 5.2.3, p. 536,
    and the resulting linear bound at the top of p. 537.
    Here L is the bound on the cutoff derivative. *)
Theorem elliptic_weak_cutoff_gradient_bound
    (L p a om ch u v : R) :
  0 <= c -> c <= M -> 0 < L -> 0 <= p -> 0 <= a ->
  0 <= om -> 0 <= ch -> 0 <= u ->
  a <= u ->
  (exists q : R, is_elliptic_energy U A P P q /\ q <= M * (L * p)^+2 /\
      c * u^+2 <= q + v) ->
  v <= om * (L * p) + om * u + ch * p ->
  c * a <= om + ch/L + Num.sqrt c * Num.sqrt M * (L * p).
Proof.
move=> hc hcM hL hp ha hom hch hu haU [q [hEnergy [hq hCoercive]]] hv.
have hCh : (ch/L) * (L * p) = ch * p.
  by rewrite mulrA divfK ?gt_eqF.
have hCombined : c * u^+2 <= M * (L * p)^+2 + om * (L * p) + om * u + (ch/L) * (L * p).
  rewrite hCh; lra.
have h := @elliptic_weak_quadratic_estimate R c M om (ch/L) (L * p) u
  hc hcM hom (divr_ge0 hch (ltW hL)) (mulr_ge0 (ltW hL) hp) hu hCombined.
exact: le_trans (ler_wpM2l hc haU) h.
Qed.
End WeakCutoffBound.
