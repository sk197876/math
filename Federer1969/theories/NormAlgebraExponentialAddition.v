(** Federer (1969), 5.4.11, p. 633. The addition law for the
    exponential of two scalar multiples of the same operator. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology sequences.
From Federer Require Import AlgebraUP AlgebraPowers Bilinear DividedBinomial
  RealNormUP NormMetric NormMetricSubtractContinuity NormBoundedBilinearUP
  BoundedBilinearContinuity TopologicalProductMaps GeometricUniformTail.
From Federer Require Import NormAlgebraExponentialSeries NormAlgebraExponentialRemainder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ExponentialAddition.
Variables (R : realType) (A : algebra R) (N : A -> R) (hN : is_real_norm N).
Hypothesis hM : forall x y, N (alg_mul A x y) <= N x * N y.
Local Notation mul := (alg_mul A).
Local Notation S := (@norm_algebra_exponential_partial R A).
Local Notation P := (fun x n => S x n.+1).
Local Notation T := (real_norm_metric_space hN).
Variable E : A -> A.
Hypothesis hE : forall x, (fun n => (S x n : T)) @ \oo --> (E x : T).

(** Source for [norm_algebra_exponential_shifted_limit]:
    5.4.11, p. 633. The opening series for exp. This supporting step
    passes to the same limit after shifting the prefix length by one. *)
Lemma norm_algebra_exponential_shifted_limit x : (fun n => (P x n : T)) @ \oo --> (E x : T).
Proof.
move=> W hW.
have [j _ hj] := @hE x W hW.
exists j; first exact I.
move=> n hn; exact (hj n.+1 (leq_trans hn (leqnSn n))).
Qed.

(** Source for [norm_algebra_exponential_zero]:
    5.4.11, p. 633. The value exp(0) used in the correction formula.
    Direct formalisation in a normed algebra by evaluating the series. *)
Theorem norm_algebra_exponential_zero : E 0 = alg_one A.
Proof.
have hSum n : P 0 n = alg_one A.
  rewrite /S big_ord_recl /= /divided_power fact0 invr1 scale1r algebra_power0.
  rewrite big1 ?addr0 // => i _.
  by rewrite /= (bil0l (alg_bilinear A)) scaler0.
have hConst : (fun n => (P 0 n : T)) @ \oo --> (alg_one A : T).
  have -> : (fun n => (P 0 n : T)) = (fun _ : nat => (alg_one A : T)).
    by apply: funext=> n; exact (hSum n).
  exact: cvg_cst.
have PF0 : ProperFilter (\oo : set_system nat) by typeclasses eauto.
have PF : ProperFilter ((fun n => (P 0 n : T)) @ \oo) :=
  @fmap_proper_filter nat T (fun n => (P 0 n : T)) \oo PF0.
exact (@cvg_unique T (@metric_hausdorff R T) _ PF (E 0) (alg_one A)
  (@norm_algebra_exponential_shifted_limit 0) hConst).
Qed.

(** Source for [norm_algebra_exponential_scaled_add]:
    5.4.11, p. 633. The addition identity for scalar multiples of one
    endomorphism. Direct formalisation by passing to the limit in the
    finite product. *)
Theorem norm_algebra_exponential_scaled_add (x : A) (s t : R) :
  E ((s+t) *: x) = mul (E (s *: x)) (E (t *: x)).
Proof.
pose a := s *: x.
pose b := t *: x.
pose c := (s+t) *: x.
pose D n := (mul (P a n) (P b n) - P c n : T).
pose q := (1/2:R).
have hq : 0 < q < 1.
  apply/andP; split; rewrite /q; first by rewrite divr_gt0 ?ltr0n.
  by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have [C [hC hBound]] := @norm_algebra_exponential_scaled_remainder R A N hN hM x s t.
have hDzero : D @ \oo --> (0:T).
  move=> W hW.
  have [e he hBall] := (metricType_numDomainType.nbhs_mdistP (0:T) W).1 hW.
  have [j hj] := geometric_uniform_tail hq hC he.
  exists j; first exact I.
  move=> n hn.
  apply: hBall.
  change (N (0-D n) < e).
  rewrite sub0r (real_seminorm_negate hN.1).
  exact (le_lt_trans (hBound n) (hj n hn)).
have hMul : norm_bounded_bilinear N N N mul.
  split; first exact (alg_bilinear A).
  exists 1; split; first exact ler01.
  by move=> y z; rewrite mul1r.
have hCont : continuous (fun p : T*T => (mul p.1 p.2 : T)).
  exact (@bounded_bilinear_continuous_factors R A A A N N N hN hN hN mul hMul
    [the topologicalType of (T*T)%type] (@fst T T) (@snd T T)
    (@first_projection_continuous T T) (@second_projection_continuous T T)).
have PF0 : ProperFilter (\oo : set_system nat) by typeclasses eauto.
have F0 : Filter (\oo : set_system nat) by typeclasses eauto.
have hAB : (fun n => (mul (P a n) (P b n) : T)) @ \oo --> (mul (E a) (E b) : T).
  exact (@cvg_comp2 nat T T T \oo (nbhs (E a : T)) (nbhs (E b : T)) (nbhs (mul (E a) (E b) : T))
    F0 (nbhs_filter (E a : T)) (nbhs_filter (E b : T)) (P a) (P b) mul
    (@norm_algebra_exponential_shifted_limit a) (@norm_algebra_exponential_shifted_limit b) (hCont (E a,E b))).
have hD : D @ \oo --> (mul (E a) (E b)-E c : T).
  exact (@cvg_comp2 nat T T T \oo (nbhs (mul (E a) (E b) : T)) (nbhs (E c : T))
    (nbhs (mul (E a) (E b)-E c : T)) F0 (nbhs_filter (mul (E a) (E b) : T)) (nbhs_filter (E c : T))
    (fun n => mul (P a n) (P b n)) (P c) (fun u v=>u-v) hAB (@norm_algebra_exponential_shifted_limit c)
    (@real_norm_metric_subtract_continuous R A N hN (mul (E a) (E b), E c))).
have PF : ProperFilter (D @ \oo) := @fmap_proper_filter nat T D \oo PF0.
have eD : mul (E a) (E b)-E c = 0 :=
  @cvg_unique T (@metric_hausdorff R T) _ PF _ _ hD hDzero.
symmetry; exact: subr0_eq eD.
Qed.
End ExponentialAddition.
