(** Gilbarg and Trudinger (2001), §7.5, pp. 153–154.
    Componentwise completeness of the finite Sobolev derivative
    family on an open domain of finite measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions NormDifferentialUP
  MeasureUP MeasureRestriction SymmetricMultiIndices TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ExtendedRealOrderLimit RealScalarOrderLimits ExtendedPositivePower
  ExtendedPositivePowerLimit CurrentSliceFlatError TotalScalarLpNormLaws
  TotalScalarLpLattice Distributions.
From GT2001 Require Import SobolevLpComplete SobolevLpWeakClosure.
From GT2001 Require Import SobolevSpaces.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevFamilyComplete.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Variable hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation Data := (@sobolev_derivatives R n).
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation Family k f D := (@is_sobolev_derivative_family R n U hU k p f D).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation Approx f u := (Lim (fun j => N (fun x : X => f j x-u x))).

Local Definition component_cauchy (f : nat -> X -> R) :=
  forall e : R, 0 < e -> exists j, forall i k,
    (j <= i)%N -> (j <= k)%N -> N (fun x : X => f i x-f k x) < e.

Theorem gt_7_5_sobolev_family_component_complete k (f : nat -> X -> R) (D : nat -> Data k) :
  (forall j, Family k (f j) (D j)) ->
  component_cauchy f ->
  (forall (i : 'I_k.+1) (a : symmetric_indices n i),
    component_cauchy (fun j => D j i a)) ->
  exists (u : X -> R) (E : Data k), Family k u E /\ Approx f u /\
    forall (i : 'I_k.+1) (a : symmetric_indices n i), Approx (fun j => D j i a) (E i a).
Proof.
move=> hF hf hD.
have hComplete g := @gt_7_5_total_scalar_lp_complete R T mu hm p (ltW hp) g.
have [u [hu hUL]] := hComplete f (fun j => (hF j).1) hf.
have hPart i a := hComplete (fun j => D j i a) (fun j => ((hF j).2 i a).2) (hD i a).
pose E i a := proj1_sig (cid (hPart i a)).
have hE i a := proj2_sig (cid (hPart i a)).
exists u,E; split.
- exact: (@gt_7_5_sobolev_family_component_limit R n U p mass hp hMass0 hMass hU k
    f D u E hF hu hUL hE).
split; first exact: hUL.
by move=> i a; exact: (hE i a).2.
Qed.
Local Lemma nonnegative_finite_sum_limit (I : Type) (r : seq I) (f : I -> nat -> \bar R) :
  (forall i j, (0 <= f i j < +oo)%E) ->
  (forall i, extended_order_limit (f i) 0) ->
  extended_order_limit (fun j => \sum_(i <- r) f i j) 0%:E.
Proof.
move=> hb hLim; elim: r=> [|i r ih].
  have e : (fun j => \sum_(i <- [::]) f i j) = fun _ => (0 : \bar R).
    by apply: funext=> j; rewrite big_nil.
  rewrite e; exact: (@real_constant_order_limit R 0).
have e : (fun j => \sum_(i <- i::r) f i j) =
    fun j => (f i j + \sum_(l <- r) f l j)%E.
  by apply: funext=> j; rewrite big_cons.
rewrite e.
apply: extended_order_limit_zero_add (hLim i) ih.
- by move=> j; exact: (andP (hb i j)).1.
- by move=> j; apply: sume_ge0=> l _; exact: (andP (hb l j)).1.
- by move=> j; exact: (andP (hb i j)).2.
by move=> j; apply: lte_sum_pinfty=> l _; exact: (andP (hb l j)).2.
Qed.

Local Notation DT := (@distribution_test_space R X R^o NX
  (fun t : R^o => `|t|) (inner_norm_real_norm hX) (@scalar_absolute_value_norm R) U hU).
Local Notation test := (@distribution_test_value R X R^o NX
  (fun t : R^o => `|t|) (inner_norm_real_norm hX) (@scalar_absolute_value_norm R) U hU).

(** Source for [gt_7_5_zero_trace_of_component_approximation]:
    the closure in the Sobolev norm in (7.22), pp. 153–154.
    Finitely many component errors give convergence in that norm. *)
Theorem gt_7_5_zero_trace_of_component_approximation k (phi : nat -> DT)
    (D : nat -> Data k) (u : X -> R) (E : Data k) :
  (forall j, Family k (test (phi j)) (D j)) ->
  Family k u E ->
  (forall (i : 'I_k.+1) (a : symmetric_indices n i),
    Lim (fun j => N (fun x => D j i a x-E i a x))) ->
  @in_zero_trace_sobolev_space R n U hU k p u.
Proof.
move=> hF hE hDlim.
exists E; split=> // eps heps.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hpInv : 0 < p^-1 by rewrite invr_gt0.
have hpE : (1 <= p%:E)%E by rewrite lee_fin ltW.
pose diff i a j := fun x : X => E i a x-D j i a x.
have hDiff i a j : L (diff i a j).
  exact: (@total_scalar_lp_subtract R T mu hm p%:E _ _ ((hE.2 i a).2) ((hF j).2 i a).2).
pose s i a j := extended_positive_power (total_scalar_lp_norm mu p%:E (diff i a j)) p.
have hNorm0i i a j : (0 <= total_scalar_lp_norm mu p%:E (diff i a j))%E.
  exact: (@total_scalar_lp_norm_nonnegative R T mu hm p%:E _ hpE (hDiff i a j).2.1).
have hTerm i a j : (0 <= s i a j < +oo)%E.
  rewrite /s extended_positive_power_nonnegative /=.
  rewrite (@extended_positive_power_finite_iff R _ p (hNorm0i i a j) hp0).
  by rewrite -(@finite_total_scalar_lp_norm_exact R T mu hm p%:E _ (hDiff i a j)) ltry.
have hTermLim i a : extended_order_limit (s i a) 0.
  have e j : total_scalar_lp_norm mu p%:E (diff i a j) =
      (N (fun x : X => D j i a x-E i a x))%:E.
    rewrite /diff.
    have ex : (fun x : X => E i a x-D j i a x) = fun x : X => (-1)*(D j i a x-E i a x).
      by apply: funext=> x; rewrite mulN1r opprB.
    rewrite ex (@total_scalar_lp_norm_scale R T mu hm p%:E (-1) _ hpE) ?normrN ?normr1 ?mul1e.
    - symmetry; apply: (@finite_total_scalar_lp_norm_exact R T mu hm).
      exact: (@total_scalar_lp_subtract R T mu hm p%:E _ _ ((hF j).2 i a).2 (hE.2 i a).2).
    exact: (@total_scalar_lp_subtract R T mu hm p%:E _ _ ((hF j).2 i a).2 (hE.2 i a).2).2.1.
  have h := @extended_positive_power_order_limit R
    (fun j => total_scalar_lp_norm mu p%:E (diff i a j)) 0 p (hNorm0i i a) (lexx _) hp0.
  rewrite extended_positive_power_zero //= in h.
  apply: h.
  have ex : (fun j => total_scalar_lp_norm mu p%:E (diff i a j)) =
      (fun j => (N (fun x : X => D j i a x-E i a x))%:E).
    by apply: funext=> j; exact: e.
  rewrite ex; exact: hDlim.
pose row (i : 'I_k.+1) j := (\sum_(a : symmetric_indices n i) s i a j)%E.
have hRow i j : (0 <= row i j < +oo)%E.
  apply/andP; split.
  - by apply: sume_ge0=> a _; exact: (andP (hTerm i a j)).1.
  by apply: lte_sum_pinfty=> a _; exact: (andP (hTerm i a j)).2.
have hRowLim i : extended_order_limit (row i) 0.
  exact: (@nonnegative_finite_sum_limit _ (index_enum _) (s i) (hTerm i) (hTermLim i)).
pose sum j := (\sum_(i < k.+1) row i j)%E.
have hSum0 j : (0 <= sum j)%E.
  by apply: sume_ge0=> i _; exact: (andP (hRow i j)).1.
have hSumLim : extended_order_limit sum 0.
  exact: (@nonnegative_finite_sum_limit _ (index_enum _) row hRow hRowLim).
have hTraceLim := @extended_positive_power_order_limit R sum 0 p^-1 hSum0 (lexx _) hpInv hSumLim.
rewrite extended_positive_power_zero // in hTraceLim.
have he : (0 < eps%:E)%E by rewrite lte_fin.
have [j hj] := hTraceLim.2 _ he.
exists (phi j), (D j); split; first exact: hF.
exact: (hj j (leqnn _)).
Qed.
Theorem gt_7_5_zero_trace_of_component_cauchy k (phi : nat -> DT) (D : nat -> Data k) :
  (forall j, Family k (test (phi j)) (D j)) ->
  component_cauchy (fun j => test (phi j)) ->
  (forall (i : 'I_k.+1) (a : symmetric_indices n i),
    component_cauchy (fun j => D j i a)) ->
  exists u : X -> R, @in_zero_trace_sobolev_space R n U hU k p u /\
    Approx (fun j => test (phi j)) u.
Proof.
move=> hF hf hD.
have [u [E [hE [hUlim hDlim]]]] := gt_7_5_sobolev_family_component_complete hF hf hD.
exists u; split=> //.
exact: (@gt_7_5_zero_trace_of_component_approximation k phi D u E hF hE hDlim).
Qed.
End SobolevFamilyComplete.
