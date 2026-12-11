(** Gilbarg and Trudinger (2001), §7.5, (7.22), pp. 153–154.
    The closure of the compact smooth tests is a linear subspace.
    The proof keeps the tests and each component of the weak derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions NormDifferentialUP
  MeasureUP MeasureRestriction SymmetricMultiIndices Distributions SmoothTestEvaluation SmoothFunctionSpaceLaws
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP ExtendedRealOrderLimit ExtendedPositivePower
  RealErrorOrderLimit RealScalarOrderLimits ReciprocalSequenceLimits TotalScalarLpNormLaws.
From GT2001 Require Import SobolevSpaces SobolevComponentNorm SobolevFamilyComplete.
From GT2001 Require Import SobolevLinearFamilies.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevTraceLinear.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Hypothesis hMass : mu setT=mass%:E.
Local Notation DT := (@distribution_test_space R X R^o NX _ GX GS U hU).
Local Notation hTest := (@distribution_smooth_laws R X R^o NX _ GX GS U hU).
Local Notation test := (@distribution_test_value R X R^o NX _ GX GS U hU).
Local Notation Fam := (@is_sobolev_derivative_family R n U hU k p).
Local Notation Tr := (@in_zero_trace_sobolev_space R n U hU k p).
Local Notation Data := (@sobolev_derivatives R n k).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Theorem gt_7_5_zero_trace_zero : Tr (fun _ => 0).
Proof.
have hP : (1 <= p%:E)%E by rewrite lee_fin ltW.
have hZ := @total_scalar_lp_zero R T mu hm p%:E hP.
pose Z : Data := fun _ _ _ => 0.
have hZero : Fam (fun _ => 0) Z.
  split=> // i a; split=> //.
  exact: (@gt_7_5_weak_derivative_zero R n U hU p mass hp hMass0 hMass i a).
exists Z; split=> // eps he.
have e0 : test (0 : DT) = (fun _ => 0 : R).
  change (hom_as_linear (smooth_test_values_hom hTest) (0:DT)=0).
  exact: linear0.
exists (0 : DT),Z; split; first by rewrite e0.
rewrite /sobolev_norm.
have e : (\sum_(i < k.+1) \sum_(a : symmetric_indices n i)
      extended_positive_power (total_scalar_lp_norm mu p%:E (fun x => (Z i a x-Z i a x)%R)) p)%E = 0%E.
  apply: big1=> i _; apply: big1=> a _.
  have ez : (fun x : X => Z i a x-Z i a x) = fun _ => 0.
    by apply: funext=> x; rewrite subrr.
  by rewrite ez (@total_scalar_lp_norm_zero R T mu hm p%:E hP)
    extended_positive_power_zero ?(lt_trans ltr01 hp).
rewrite e extended_positive_power_zero ?lte_fin //.
by rewrite invr_gt0; exact: lt_trans ltr01 hp.
Qed.

Theorem gt_7_5_zero_trace_affine c (f g : X -> R) :
  Tr f -> Tr g -> Tr (fun x => c*f x+g x).
Proof.
move=> [F [hF hAppF]] [G [hG hAppG]].
pose d j : R := (j.+1%:R)^-1.
have hd j : 0 < d j by rewrite /d invr_gt0 ltr0n.
have [phi hPhi] := choice (fun j => hAppF (d j) (hd j)).
have [B hB] := choice hPhi.
have [psi hPsi] := choice (fun j => hAppG (d j) (hd j)).
have [C hC] := choice hPsi.
pose theta j : DT := c*:phi j+psi j.
pose D j : Data := fun i a x => c*B j i a x+C j i a x.
pose W : Data := fun i a x => c*F i a x+G i a x.
have hAff := @gt_7_5_sobolev_family_affine R n U hU p mass hp hMass0 hMass k c.
have hD j : Fam (test (theta j)) (D j).
  have e := smooth_test_values_linear hTest c (phi j) (psi j).
  change (test (theta j) = (fun x => c*test (phi j) x+test (psi j) x)) in e.
  rewrite e.
  exact: hAff _ _ _ _ (hB j).1 (hC j).1.
have hW : Fam (fun x => c*f x+g x) W := hAff _ _ _ _ hF hG.
apply: (@gt_7_5_zero_trace_of_component_approximation R n U hU p hp k theta D _ W hD hW)=> i a.
have hS := @finite_total_scalar_lp_norm_laws R T mu hm p%:E.
have hComp (A P : Data) r : (forall l b, L (A l b)) -> (forall l b, L (P l b)) ->
    (sobolev_norm U p (fun l b x => (A l b x-P l b x)%R) < r%:E)%E ->
    L (fun x => P i a x-A i a x) /\ N (fun x => P i a x-A i a x) <= r.
  move=> hA hP hbnd.
  have hDiff l b := @total_scalar_lp_subtract R T mu hm p%:E _ _ (hA l b) (hP l b).
  split; first exact: (@total_scalar_lp_subtract R T mu hm p%:E _ _ (hP i a) (hA i a)).
  have e : (fun x => P i a x-A i a x)=(fun x => (-1)*(A i a x-P i a x)).
    by apply: funext=> x; rewrite mulN1r opprB.
  rewrite e (function_seminorm_scale hS _ (hDiff i a)) normrN normr1 mul1r.
  have hn := @gt_7_22_component_norm R n k U p (ltW hp) _ hDiff i a.
  rewrite -(@finite_total_scalar_lp_norm_exact R T mu hm p%:E _ (hDiff i a)) in hn.
  by move: (ltW (le_lt_trans hn hbnd)); rewrite lee_fin.
have hFj j := @hComp F (B j) (d j) (fun l b => (hF.2 l b).2)
  (fun l b => ((hB j).1.2 l b).2) (hB j).2.
have hGj j := @hComp G (C j) (d j) (fun l b => (hG.2 l b).2)
  (fun l b => ((hC j).1.2 l b).2) (hC j).2.
have hBound j : `|N (fun x => D j i a x-W i a x)-0| <= (`|c|+1)*d j.
  have hL := @total_scalar_lp_subtract R T mu hm p%:E _ _ ((hD j).2 i a).2 (hW.2 i a).2.
  rewrite subr0 (ger0_norm (function_seminorm_nonnegative hS hL)).
  have e : (fun x => D j i a x-W i a x) =
      (fun x => c*(B j i a x-F i a x)+(C j i a x-G i a x)).
    by apply: funext=> x; rewrite /D /W opprD addrACA mulrBr.
  rewrite e.
  have hL0 := @total_scalar_lp_scale R T mu hm p%:E c _ (hFj j).1.
  apply: le_trans (function_seminorm_triangle hS hL0 (hGj j).1) _.
  rewrite (function_seminorm_scale hS c (hFj j).1) mulrDl mul1r.
  exact: lerD (ler_wpM2l (normr_ge0 _) (hFj j).2) (hGj j).2.
apply: (@real_integral_error_comparison_limit R _ _ 0 hBound).
by move: (real_scalar_order_limit (`|c|+1) (@reciprocal_natural_order_limit R)); rewrite mulr0.
Qed.
End SobolevTraceLinear.
