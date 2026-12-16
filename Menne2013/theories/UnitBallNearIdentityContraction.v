(** Menne (2013), Theorem 3.2, p. 722. The difference of two
    Laplace iterates solves the equation with the difference of
    the two corrected loads. Use the quadratic estimate for that
    solution on the original Dirichlet ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerMetric InnerNorm HilbertFormCompactness RealMetricBackground BorelFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms MeasureUP MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  MeasurableAlmostModification PartialFunctionBasic SummableRealFunctionUP SummableIncreasingLimits.
From Giusti2003 Require Import DirichletDivergenceData DirichletDivergenceGradientLinearity
  BoundaryDivergenceCoefficientFlux.
From Menne2013 Require Import NearIdentityFluxDifference.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UnitBallNearIdentityContraction.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B := [set x : T | inner_norm hX (x-(0:T)) < 1].
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : T -> HT))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation flux := (@giusti_10_42_divergence_flux R m k).
Local Notation P f := (@giusti_10_57_divergence_data R n k (0:T) 1 f).
Local Notation dQ Q := (divergence_gradient Q).
Local Notation Sq f := (fun x : T => (NH (f x))^+2).

Theorem menne_3_2_dirichlet_iterate_difference (A0 : A) (a : X -> A) (F G g : X -> H) b delta :
  0 <= delta -> (forall x, B x -> (op (A0-a x)%R <= delta%:E)%E) ->
  (forall v w, is_borel_function (fun x : T => (elliptic_form_value (a x) v w : RT))) ->
  M (fun x => F x-G x) -> Int (Sq (fun x => F x-G x)) b ->
  let load (W : X -> H) x := g x + flux (A0-a x) (W x) in
  forall (QF : P (load F)) (QG : P (load G)),
    M (fun x => dQ QF x-dQ QG x) /\ exists d : R,
    Int (Sq (fun x => dQ QF x-dQ QG x)) d /\ d <= 2*delta^+2*b.
Proof.
move=> hDelta hA hB hFG hSquare load QF QG.
pose diff x := load F x-load G x.
have [hM [c [hc /andP [hc0 hBound]]]] :=
  @menne_3_2_corrected_load_difference_square R n k B A0 a F G g b delta hDelta hA hB hFG hSquare.
have [QD] := @giusti_10_57_ball_laplace_divergence_data R n k (0:T) 1 diff c ltr01 (conj hM hc).
pose J := [the finType of ('I_1 + bool)%type].
pose rhs (j : J) := match j with inl _ => load F | inr true => load G | inr false => diff end.
pose packet (j : J) : P (rhs j) :=
  match j as t return P (rhs t) with inl _ => QF | inr true => QG | inr false => QD end.
pose sgn (j : J) : R := if j is inl _ then 1 else -1.
have hSum (u v w : H) :
    (\sum_(j : J) sgn j*: (match j with inl _=>u | inr true=>v | inr false=>w end)) = u-(v+w).
  by rewrite big_sumType /= big_ord_recl big_ord0 big_bool scale1r addr0 !scaleN1r opprD.
have hZero x : \sum_j sgn j*:rhs j x = 0.
  have e j : rhs j x = match j with inl _=>load F x | inr true=>load G x | inr false=>diff x end.
    by case: j=> [i|[]].
  have eSum : load G x+diff x=load F x by rewrite /diff addrC subrK.
  by under eq_bigr do rewrite e; rewrite hSum eSum subrr.
have hAe := @giusti_10_57_divergence_gradient_zero_combination R m k J B
  (fun j => dQ (packet j)) rhs (fun j => divergence_test (packet j))
  (fun j => divergence_gradient_moment (packet j)) (fun j => divergence_load_moment (packet j))
  (fun j => divergence_gradient_error (packet j)) sgn
  (fun j => divergence_gradient_quadratic (packet j)) (fun j => divergence_load_quadratic (packet j))
  (fun j => divergence_equation (packet j)) (fun j => divergence_smooth_test (packet j))
  (fun j => divergence_gradient_convergence (packet j)) (fun j => (divergence_convergence (packet j)).2)
  hZero.
pose D x := dQ QF x-dQ QG x.
have hEq : measure_almost_everywhere mu [set x : T | dQ QD x=D x].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAe)=> x hx.
  have e j : dQ (packet j) x = match j with inl _=>dQ QF x | inr true=>dQ QG x | inr false=>dQ QD x end.
    by case: j=> [i|[]].
  change ((\sum_j sgn j *: dQ (packet j) x)=0) in hx.
  have eTerms : (\sum_j sgn j*:dQ (packet j) x) =
      \sum_j sgn j*:(match j with inl _=>dQ QF x | inr true=>dQ QG x | inr false=>dQ QD x end).
    by apply: eq_bigr=> j _; rewrite e.
  move: hx; rewrite eTerms hSum=> /subr0_eq h.
  change (dQ QD x = D x).
  by rewrite /D h [dQ QG x+_]addrC addrK.
have [hMQ hQ] := divergence_gradient_quadratic QD.
split.
- apply: (@measurable_function_almost_equal R T HT mu hm _ _ hMQ).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEq)=> x hx.
  by exists (D x); split.
exists (divergence_gradient_moment QD); split.
- apply: (@summable_total_almost_equal_integral R T mu hm _ _ _ hQ).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEq)=> x hx.
  change ((NH (dQ QD x))^+2 = (NH (D x))^+2).
  by rewrite hx.
have hC := divergence_energy_bound QD.
have eC := EFin_inj (measure_integral_unique (divergence_load_quadratic QD).2 hc).
rewrite eC in hC.
have e : 2*(delta^+2*b) = 2*delta^+2*b by ring.
rewrite -e.
exact: le_trans hC (@ler_wpM2l R 2 (ler0n R 2) _ _ hBound).
Qed.
End UnitBallNearIdentityContraction.
