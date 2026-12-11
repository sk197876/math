(** Allard (1972), 3.5(2), p. 432, finite integral sums. A finite
    family of varifolds has a Radon sum. Extending an integral family
    by the empty set varifold makes the integral series theorem apply.
    Menne (2010), 3.6, p. 382, uses this for translated pieces. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MeasureUP MeasureBasic MeasureBinaryAddition SubgraphRadonMeasureSum
  NonnegativeSum NonnegativeSumSupport NonnegativeSumRestriction CompactSupportFunctionUP
  MeasureAlmostUP MeasureConullZeroIntegral VariationIntegralMeasure VariationMeasureIntegral
  SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardRectifiableDensity AllardRectifiableSeries AllardWeakTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section FiniteIntegralVarifoldSum.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation empty_V := (@set_varifold R n k (@set0 X)).

Lemma allard_empty_integral_varifold : is_integral_varifold empty_V.
Proof.
have rectifiable := @empty_locally_rectifiable R n k.
split; first exact: set_varifold_is_varifold rectifiable.
exists (fun _ => 1%N), (fun _ => set0), (fun _ => empty_V); split=> //.
- by move=> i; exact: set_varifold_set_varifold rectifiable.
- move=> A; rewrite empty_set_varifold; symmetry.
  by apply: nonnegative_sum_zero=> i _; rewrite mule0.
Qed.

Lemma allard_finite_varifold_sum j (V : 'I_j -> set GB -> \bar R) :
  (forall i, is_varifold (V i)) -> is_varifold (fun A => \sum_(i : 'I_j) V i A).
Proof.
elim: j V=> [|j ih] V is_V.
  have -> : (fun A => \sum_(i : 'I_0) V i A) = empty_V.
    by apply: funext=> A; rewrite big_ord0 empty_set_varifold.
  exact: (allard_empty_integral_varifold).1.
have [measure_tail radon_tail] := ih (fun i => V (lift ord0 i)) (fun i => is_V _).
have [measure_head radon_head] := is_V ord0.
have -> : (fun A => \sum_(i : 'I_j.+1) V i A) =
    (fun A => V ord0 A + \sum_(i : 'I_j) V (lift ord0 i) A).
  by apply: funext=> A; rewrite big_ord_recl.
constructor.
- exact: measure_binary_addition_is_measure measure_head measure_tail.
- exact: radon_measure_binary_addition measure_head measure_tail radon_head radon_tail.
Qed.

Theorem allard_finite_integral_varifold_sum j (V : 'I_j -> set GB -> \bar R) :
  (forall i, is_integral_varifold (V i)) -> is_integral_varifold (fun A => \sum_(i : 'I_j) V i A).
Proof.
move=> integral_V.
pose W (i : nat) := if insub i is Some q then V q else empty_V.
have integral_W i : is_integral_varifold (W i).
  by rewrite /W; case: insub=> [q|]; [exact: integral_V | exact: allard_empty_integral_varifold].
have varifold_sum := allard_finite_varifold_sum (fun i => (integral_V i).1).
apply: (@allard_3_5_2_integral R n k (fun _ => 1%N) W _ (fun _ => ltn0Sn 0) integral_W varifold_sum).
move=> A; rewrite (@nonnegative_sum_ext R nat setT _ (fun i => W i A)); last first.
  by move=> i _; change (1 * W i A = W i A); rewrite mul1e.
have mask i : W i A = (if i \in [set q : nat | (q < j)%N] then W i A else 0).
  have mem_lt : (i \in [set q : nat | (q < j)%N]) = (i < j)%N.
    by apply/idP/idP; [move/set_mem | move=> inside; exact: mem_set inside].
  rewrite /W mem_lt; case: insubP=> [q _ <-|_].
  - by rewrite ltn_ord.
  - by rewrite empty_set_varifold; case: (i < j)%N.
rewrite (@nonnegative_sum_ext R nat setT _ (fun i => if i \in [set q : nat | (q < j)%N] then W i A else 0));
  last by move=> i _; exact: mask.
rewrite nonnegative_sum_restrict setTI nonnegative_sum_nat_prefixE; last first.
  by move=> i; exact: (@measure_nonnegative R GB (W i) (varifold_measure (integral_W i).1) A).
apply: eq_bigr=> i _; rewrite /W.
by rewrite (valK i).
Qed.

End FiniteIntegralVarifoldSum.

Section FiniteVarifoldSumTests.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation empty_V := (@set_varifold R n k (@set0 X)).
Local Open Scope ring_scope.

Lemma allard_finite_varifold_sum_positive_test j (V : 'I_j -> set GB -> \bar R) (f : GB -> R) :
  (forall i, is_varifold (V i)) -> compactly_supported_continuous_functions f ->
  (forall z, 0 <= f z) -> radon_value (fun A => (\sum_(i : 'I_j) V i A)%E) f =
    \sum_(i : 'I_j) radon_value (V i) f.
Proof.
move=> is_V compact_f positive.
elim: j V is_V=> [|j ih] V is_V.
  have -> : (fun A => (\sum_(i : 'I_0) V i A)%E) = empty_V.
    by apply: funext=> A; rewrite big_ord0 empty_set_varifold.
  rewrite big_ord0.
  have measure_zero := varifold_measure (@allard_empty_integral_varifold R n k).1.
  have zero := @measure_almost_zero_integral R GB empty_V measure_zero (real_total_integrand f)
    (ltac:(by rewrite /measure_almost_everywhere empty_set_varifold)).
  exact: radon_valueP zero.
pose tail A := (\sum_(i : 'I_j) V (lift ord0 i) A)%E.
have is_tail := allard_finite_varifold_sum (fun i => is_V (lift ord0 i)).
have is_head := is_V ord0.
have integral_head := radon_value_integral (varifold_measure is_head) (varifold_radon is_head) compact_f.
have integral_tail := radon_value_integral (varifold_measure is_tail) (varifold_radon is_tail) compact_f.
have integral_sum := @variation_measure_real_integral R GB (V ord0) tail
  (varifold_measure is_head) (varifold_measure is_tail) f _ _ positive integral_head integral_tail.
have -> : (fun A => (\sum_(i : 'I_j.+1) V i A)%E) = variation_measure (V ord0) tail.
  by apply: funext=> A; rewrite big_ord_recl.
rewrite big_ord_recl -(ih (fun i => V (lift ord0 i)) (fun i => is_V _)).
exact: radon_valueP integral_sum.
Qed.

End FiniteVarifoldSumTests.
