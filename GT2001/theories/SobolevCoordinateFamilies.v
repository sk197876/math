(** Gilbarg and Trudinger (2001), (7.16) and (7.22), pp. 149 and 153.
    Assemble the Sobolev derivative families of orders up to two
    from the scalar coordinate weak derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanLebesgueDimensions HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  Distributions SymmetricMultiIndices SymmetricMonomialTuples Hom FiniteCoordinates
  DistributionIteratedDerivative MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  TotalScalarPairing MeasureHolderScalar MeasureLpNormUP MeasureIntegralGraphEquivalence ConjugateExponents.
From GT2001 Require Import WeakDerivative SobolevSpaces SobolevLocalIntegrability
  SobolevCompactTestLp SobolevTraceGradientApproximation.
From GT2001 Require Import SobolevSecondDerivative SobolevCoordinateMultiindices.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevCoordinateFamilies.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation ex := (@coordinate_basis R n).
Local Notation DT := (@distribution_test_space R X R^o NX _ GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX _ GX GS U hU).
Local Notation L p := (total_scalar_lp mu p%:E).
Local Notation Weak a f v := (has_weak_derivative hU a f v).
Local Notation oi := (@gt_one_coordinate_multiindex n).

Lemma gt_7_22_order_zero_of_lp (p mass : R) (u : X -> R) (a : symmetric_indices n 0) :
  1 < p -> 0 <= mass -> mu setT=mass%:E -> L p u -> Weak a u u.
Proof.
move=> hp hMass hFin hu.
have hLoc := @gt_7_22_lp_locally_integrable R n U p mass u hp hMass hFin hu.
split=> // theta.
pose q := finite_conjugate_exponent p.
have hp1 := ltW hp.
have hq1 := ltW (@finite_conjugate_exponent_strict R p hp).
have hTheta := @gt_7_24_smooth_test_lp R n U hU theta q hq1.
have hP := @finite_total_scalar_lp_norm_exact R T mu hm p%:E u hu.
have hQ := @finite_total_scalar_lp_norm_exact R T mu hm q%:E (tv theta) hTheta.
have [b [hb _]] := @measure_holder_scalar_finite R T mu hm p q _ _
  (total_scalar_function u) (total_scalar_function (tv theta)) hp1 hq1
  (@finite_conjugate_exponent_reciprocals R p hp) hu.2.1 hTheta.2.1 (esym hP) (esym hQ).
have hI : is_measure_integral mu (real_total_integrand (fun x => u x*tv theta x)) b%:E.
  exact: (@measure_integral_graph_equivalent R T mu _ _ b%:E (total_scalar_product_integrand_graph u (tv theta)) hb).
have hB := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hUM).1 hI.
have e : (symmetric_monomial_tuple ex a : seq X) = [::].
  apply/eqP; by rewrite -size_eq0 size_tuple.
exists b; by rewrite e expr0 mul1r.
Qed.

Theorem gt_7_22_sobolev_family_from_coordinate_derivatives k (p mass : R) (u : X -> R)
    (v : 'I_n -> X -> R) (w : 'I_n -> 'I_n -> X -> R) :
  (k <= 2)%N -> 1 < p -> 0 <= mass -> mu setT=mass%:E -> L p u ->
  (forall i, Weak (oi i) u (v i) /\ L p (v i)) ->
  ((k == 2)%N -> forall i j, Weak (oi j) (v i) (w i j) /\ L p (w i j)) ->
  exists D : @sobolev_derivatives R n k, is_sobolev_derivative_family hU p u D /\
    forall (d : 'I_k.+1) (a : symmetric_indices n d),
      [\/ (val d = 0%N /\ D d a=u),
          (val d = 1%N /\ exists i, D d a=v i)
        | (val d = 2%N /\ exists i j, D d a=w i j)].
Proof.
move=> hk hp hMass hFin hu hv hw.
have hEach (d : 'I_k.+1) (a : symmetric_indices n d) :
    exists z, (Weak a u z /\ L p z) /\
      [\/ (val d = 0%N /\ z=u), (val d = 1%N /\ exists i, z=v i) | (val d = 2%N /\ exists i j, z=w i j)].
  have hd : (d <= k)%N by rewrite -ltnS; exact: ltn_ord.
  move: a.
  case: d hd=> [[|[|[|d]]] hD] //= hd a.
  - exists u; split; last by apply: Or31.
    exact: (conj (@gt_7_22_order_zero_of_lp p mass u a hp hMass hFin hu) hu).
  - have [i ->] := gt_7_22_single_coordinate_index a.
    exists (v i); split; first exact: hv.
    by apply: Or32; split=> //; exists i.
  - have [i [j ->]] := gt_7_22_pair_coordinate_index a.
    have eK : (k==2)%N by rewrite eqn_leq hk hd.
    have [hWij hLij] := hw eK i j.
    exists (w i j); split.
    + exact: (conj (@gt_7_22_iterated_first_weak_derivative R n U hU u (v i) (w i j) i j (hv i).1 hWij) hLij).
    by apply: Or33; split=> //; exists i,j.
  by have := leq_trans hd hk; rewrite !ltnS.
pose selected d a := @cid (X -> R) _ (hEach d a).
exists (fun d a => proj1_sig (selected d a)); split.
- by split=> // d a; exact: (proj2_sig (selected d a)).1.
by move=> d a; exact: (proj2_sig (selected d a)).2.
Qed.
End SobolevCoordinateFamilies.
