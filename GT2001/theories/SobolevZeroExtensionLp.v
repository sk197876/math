(** Gilbarg and Trudinger (2001), §7.5. Pass the weak derivative
    of the zero extensions through finite-exponent approximation
    on a finite-measure domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness NormOpenDomainLaws
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm TotalLoneSummability
  TotalScalarCutoff ExtendedRealOrderLimit RealScalarOrderLimits RealErrorOrderLimit
  RealPower ConjugateExponents SymmetricMultiIndices.
From GT2001 Require Import WeakDerivative SobolevZeroExtension SobolevLonePassage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ZeroExtensionLp.
Variables (R : realType) (n i : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation full := (setT : set XT).
Local Notation hFull := (fun x (_ : full x) => @norm_full_domain_interior R X NX x).
Variable U : set XT.
Hypothesis hU : measure_measurable Leb (U : set T).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation cut f := (total_scalar_cutoff (U : set T) f).
Variables (p m : R).
Hypothesis hp : 1 < p.
Hypothesis hm0 : 0 <= m.
Hypothesis hmE : mu setT = m%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation q := (finite_conjugate_exponent p).
Local Notation lim_zero a := (extended_order_limit (fun j => (a j)%:E) 0).

Local Lemma gt_finite_mass_lp_error_to_lone (u : T -> R) (f : nat -> T -> R) :
  L u -> (forall j, L (f j)) ->
  lim_zero (fun j => N (fun x => f j x-u x)) ->
  exists e : nat -> R, (forall j, Int (fun x => `|f j x-u x|) (e j)) /\ lim_zero e.
Proof.
move=> hu hf hLimit.
have hEach j := @gt_7_5_finite_mass_lone_bound R T mu hm p hp m (fun x => f j x-u x)
  hm0 hmE (@total_scalar_lp_subtract R T mu hm p%:E _ _ (hf j) hu).
have [a ha] := choice hEach.
exists a; split; first by move=> j; exact: (ha j).1.
have hErr j : `|a j-0| <= real_power m q^-1 * N (fun x => f j x-u x).
  by rewrite subr0; exact: (ha j).2.
apply: real_integral_error_comparison_limit hErr _.
by move: (real_scalar_order_limit (real_power m q^-1) hLimit); rewrite mulr0.
Qed.

Theorem gt_7_5_zero_extension_weak_derivative_lp (alpha : symmetric_indices n i)
    (u v : T -> R) (f g : nat -> T -> R) :
  L u -> L v -> (forall j, L (f j)) -> (forall j, L (g j)) ->
  lim_zero (fun j => N (fun x => f j x-u x)) ->
  lim_zero (fun j => N (fun x => g j x-v x)) ->
  (forall j, @has_weak_derivative R n full hFull i alpha (cut (f j)) (cut (g j))) ->
  @has_weak_derivative R n full hFull i alpha (cut u) (cut v).
Proof.
move=> hu hv hf hg hFu hGv hTest.
have hU1 := @gt_7_5_finite_mass_lone R T mu hm p hp m u hm0 hmE hu.
have hV1 := @gt_7_5_finite_mass_lone R T mu hm p hp m v hm0 hmE hv.
have [a ha] := @total_lone_summable_real R T mu hm _ hU1.
have [b hb] := @total_lone_summable_real R T mu hm _ hV1.
have [eu [hEU hUL]] := gt_finite_mass_lp_error_to_lone hu hf hFu.
have [ev [hEV hVL]] := gt_finite_mass_lp_error_to_lone hv hg hGv.
exact: (@gt_7_5_zero_extension_weak_derivative R n U hU i alpha u v f g a b eu ev
  ha hb hEU hEV hUL hVL hTest).
Qed.
End ZeroExtensionLp.
