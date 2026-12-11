(** Gilbarg and Trudinger (2001), §7.5, p. 154. The closure
    defining W^{k,p}_0 is closed under componentwise Sobolev convergence.
    Weak derivative uniqueness allows the approximating functions and the
    convergent sequence to use independent representatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions NormDifferentialUP
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic SymmetricMultiIndices TotalScalarLpUP
  TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality TotalScalarLpLattice
  FunctionLatticeSeminormUP Distributions ExtendedRealOrderLimit RealErrorOrderLimit ReciprocalSequenceLimits.
From GT2001 Require Import SobolevSpaces SobolevComponentNorm SobolevDerivativeUniqueness
  SobolevFamilyComplete.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevZeroTraceLimit.
Variables (R : realType) (n k : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation DT := (@distribution_test_space R X R^o NX
  (fun t : R^o => `|t|) (inner_norm_real_norm hX) (@scalar_absolute_value_norm R) U hU).
Local Notation Data := (@sobolev_derivatives R n k).
Local Notation Family := (@is_sobolev_derivative_family R n U hU k p).
Local Notation Trace := (@in_zero_trace_sobolev_space R n U hU k p).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Theorem gt_7_5_zero_trace_of_sobolev_component_limit (f : nat -> X -> R)
    (D : nat -> Data) (u : X -> R) (E : Data) :
  (forall j, Family (f j) (D j)) -> (forall j, Trace (f j)) -> Family u E ->
  (forall (i : 'I_k.+1) (a : symmetric_indices n i),
    Lim (fun j => N (fun x => D j i a x-E i a x))) -> Trace u.
Proof.
move=> hF hTrace hE hLim.
pose c j : R := (j.+1%:R)^-1.
have hC j : 0 < c j by rewrite /c invr_gt0 ltr0n.
have hPick j : exists A, Family (f j) A /\
    exists (phi : DT) B, Family (distribution_test_value phi) B /\
    (sobolev_norm U p (fun i a x => (A i a x-B i a x)%R) < (c j)%:E)%E.
  have [A [hA hApp]] := hTrace j.
  exists A; split=> //.
  exact: hApp (c j) (hC j).
have [A hA] := choice hPick.
have [phi hPhi] := choice (fun j => (hA j).2).
have [B hB] := choice hPhi.
apply: (@gt_7_5_zero_trace_of_component_approximation R n U hU p hp k phi B u E
  (fun j => (hB j).1) hE)=> i a.
have hL j := ((hF j).2 i a).2.
have hAi j := ((hA j).1.2 i a).2.
have hBi j := ((hB j).1.2 i a).2.
have hEi := (hE.2 i a).2.
have hs (g h : X -> R) := @total_scalar_lp_subtract R T mu hm p%:E g h.
have hNorm := @finite_total_scalar_lp_norm_laws R T mu hm p%:E.
have hSmall j : N (fun x => B j i a x-D j i a x) <= c j.
  have hEq := @gt_7_22_weak_derivative_unique_lp R n i U hU hUM p mass a
    (f j) (D j i a) (A j i a) hp hMass0 hMass ((hF j).2 i a).1
    ((hA j).1.2 i a).1 (hL j) (hAi j).
  have hErr : N (fun x => B j i a x-D j i a x) = N (fun x => B j i a x-A j i a x).
    rewrite /finite_total_scalar_lp_norm.
    congr fine.
    apply: (@total_scalar_lp_norm_almost_equal R T mu hm p%:E _ _
      (hs _ _ (hBi j) (hL j)) (hs _ _ (hBi j) (hAi j))).
    apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEq)=> x hx.
    change (B j i a x-D j i a x=B j i a x-A j i a x).
    by rewrite hx.
  have hRev : (fun x => B j i a x-A j i a x) =
      (fun x => (-1)*(A j i a x-B j i a x)).
    by apply: funext=> x; rewrite mulN1r opprB.
  rewrite hErr hRev (function_seminorm_scale hNorm _ (hs _ _ (hAi j) (hBi j))) normrN normr1 mul1r.
  have hPart := @gt_7_22_component_norm R n k U p (ltW hp)
    (fun l b x => A j l b x-B j l b x)
    (fun l b => hs _ _ (((hA j).1.2 l b).2) (((hB j).1.2 l b).2)) i a.
  rewrite -(@finite_total_scalar_lp_norm_exact R T mu hm p%:E _ (hs _ _ (hAi j) (hBi j))) in hPart.
  by move: (ltW (le_lt_trans hPart (hB j).2)); rewrite lee_fin.
apply: real_error_extended_order_limit=> eps he.
have hHalf : 0 < eps/2 by rewrite divr_gt0 ?ltr0n.
have [j hj] := (@reciprocal_natural_order_limit R).2 (eps/2)%:E ltac:(by rewrite lte_fin).
have [l hl] := (hLim i a).2 (eps/2)%:E ltac:(by rewrite lte_fin).
exists (maxn j l)=> m hm0.
have hjm := hj m (leq_trans (leq_maxl _ _) hm0).
have hlm := hl m (leq_trans (leq_maxr _ _) hm0).
rewrite lte_fin -/c in hjm.
rewrite lte_fin in hlm.
rewrite subr0 (ger0_norm (function_seminorm_nonnegative hNorm (hs _ _ (hBi m) hEi))).
have e : (fun x => B m i a x-E i a x) =
    (fun x => (B m i a x-D m i a x)+(D m i a x-E i a x)).
  by apply: funext=> x; rewrite addrA subrK.
rewrite e.
apply: le_lt_trans (function_seminorm_triangle hNorm (hs _ _ (hBi m) (hL m))
  (hs _ _ (hL m) hEi)) _.
have h := ltrD (le_lt_trans (hSmall m) hjm) hlm.
have e2 : eps/2+eps/2=eps := esym (splitr eps).
by move: h; rewrite e2.
Qed.
End SobolevZeroTraceLimit.
