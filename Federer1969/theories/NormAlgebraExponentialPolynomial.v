(** Federer (1969), 5.4.11, p. 633. The exponential near zero
    is the uniformly convergent series of its homogeneous terms. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import TensorUP Hom AlgebraUP AlgebraPowers Bilinear DividedBinomial
  GradedComponents SymmetricForms SymmetricFormZero SymmetricFormIsomorphism SymmetricGrading
  SymmetricLowPowers HomogeneousPolynomialFunctions SymmetricFormProduct SymmetricPolynomialProduct
  PolynomialDiagonalNorm RealNormUP NormMetric NormAnalyticUP NormPolynomialSeriesAnalytic
  NormDifferentialUP NormBoundedBilinearUP BoundedBilinearContinuity NormClassZeroTopology
  NormClassOneUP NormRegularity NormRegularityOperations NormRegularityBilinear
  NormOpenDomainLaws CompleteMetricUP.
From Federer Require Import NormAlgebraExponentialSeries.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ExponentialPolynomials.
Variables (R : realType) (A : algebra R) (N : A -> R) (hN : is_real_norm N).
Hypothesis hM : forall x y, N (alg_mul A x y) <= N x * N y.
Local Notation mul := (alg_mul A).
Local Notation one := (alg_one A).
Local Notation p := (@algebra_power R A).
Local Notation dp := (@divided_power R A).
Local Notation T := (real_norm_metric_space hN).

(** Source for [algebra_power_homogeneous]:
    5.4.11, p. 633. Smoothness of the exponential used in the definition
    of the corrected frame. This supporting lemma represents each power by
    a homogeneous polynomial. *)
Lemma algebra_power_homogeneous n : @is_homogeneous_polynomial R A A n (fun x => p x n).
Proof.
have [f1 h1] : @is_homogeneous_polynomial R A A 1%N (fun x => x).
  pose h := hom_of_linear (symmetric_first_inverse A).
  exists (hom_to_sform h)=> x.
  have hfact : (1`!%:R:R) = 1 by rewrite /= mulr1n.
  rewrite sform_polynomial_diagonal_value hfact invr1 scale1r.
  rewrite hom_to_sformE /h hom_of_linearE.
  change (x = symmetric_degree_one A (component_val (symmetric_tuple_component [tuple x | _ < 1]))).
  rewrite symmetric_tuple_componentE symmetric_degree_one_word.
  have he : enum 'I_1 = [:: ord0] by apply: (inj_map val_inj); rewrite val_enum_ord.
  by rewrite /= he.
elim: n=> [|n [f hf]].
- exists (zero_sform A one)=> x.
  by rewrite algebra_power0 sform_polynomial_diagonal_value zero_sformE fact0 invr1 scale1r.
rewrite -[n.+1]add1n.
exists (sform_product (alg_bilinear A) f1 f)=> x.
by rewrite (homogeneous_polynomial_product (@pchar_num R)) -h1 -hf algebra_power_add algebra_power1.
Qed.

(** Source for [algebra_divided_power_homogeneous]:
    5.4.11, p. 633. Smoothness of the exponential used in the correction.
    This supporting lemma retains the degree after dividing the power by
    its factorial. *)
Lemma algebra_divided_power_homogeneous n : @is_homogeneous_polynomial R A A n (fun x => dp x n).
Proof.
have [f hf] := algebra_power_homogeneous n.
pose c := ((n`!)%:R:R)^-1.
exists (c *: f)=> x.
have e := congr1 (fun g : A -> A => g x) (linZ (@sform_polynomial_linear R A A n) c f).
change (sform_polynomial_value (c *: f) x = c *: sform_polynomial_value f x) in e.
by rewrite e -hf /dp /c.
Qed.

(** Source for [norm_algebra_power_class]:
    5.4.11, p. 633. Smoothness of the exponential used in the correction.
    This supporting lemma proves that finite pointwise powers preserve the
    class of a map. *)
Lemma norm_algebra_power_class D k (f : A -> A) :
  (forall x,D x -> norm_domain_interior N D x) -> norm_class hN hN D f k ->
  forall n, norm_class hN hN D (fun x => p (f x) n) k.
Proof.
move=> hOpen hf.
have hMul : norm_bounded_bilinear N N N mul.
  split; first exact (alg_bilinear A).
  exists 1; split; first exact ler01.
  move=> a b; by rewrite mul1r; exact (hM a b).
elim=> [|n ih]; first exact: norm_class_constant hOpen.
change (norm_class hN hN D (fun x => mul (f x) (p (f x) n)) k).
exact (@norm_class_bilinear R A A A A N N N N hN hN hN hN D f
  (fun x => p (f x) n) mul k hMul hf ih).
Qed.

(** Source for [norm_algebra_exponential_analytic_at_zero]:
    5.4.11, p. 633. Smoothness of the exponential used in the definition
    of the corrected frame. This supporting proof uses the homogeneous
    series criterion of 3.1.24 at zero. *)
Theorem norm_algebra_exponential_analytic_at_zero (E : A -> A)
    (hC : is_complete_metric_space T) :
  (forall e, 0 < e -> exists j : nat,
      forall n, (j <= n)%N -> forall x, N x <= 1 ->
        N (norm_algebra_exponential_partial x n - E x) < e) ->
    @norm_analytic_at R A A N N hN hN setT E 0.
Proof.
move=> hSeries; apply: (@norm_polynomial_series_analytic R A A N N hN hN hC).
pose U := [set x : A | N (x-0) < 1].
have hu : U 0 by rewrite /U /= subrr (real_seminorm_zero hN.1).
exists U; split.
- exact: (@norm_open_ball_domain_interior R A N hN 0 1 0 hu).
split; first by move=> x _.
exists (fun n x => dp x n); split.
- move=> n; split; first exact: algebra_divided_power_homogeneous.
  have hOpen x (_ : setT x) : norm_domain_interior N setT x.
    exists 1; split; first exact ltr01.
    by move=> y _.
  pose idA := hom_of_linear (linear_id A).
  have hId : norm_bounded_linear N N idA.
    exists 1; split; first exact ler01.
    by move=> x; rewrite /idA hom_of_linearE mul1r.
  have hid : norm_class hN hN setT (fun x : A => x) 0%N := @norm_class_linear R A A N N hN hN setT idA 0%N hOpen hId.
  have hP := @norm_algebra_power_class setT 0 (fun x : A => x) hOpen hid n.
  have hCoef : norm_class hN (scalar_absolute_value_norm R) setT (fun _ : A => ((n`!)%:R:R)^-1) 0%N.
    exact: norm_class_constant hOpen.
  have hDP := norm_class_scalar_product hCoef hP.
  move=> x.
  exact (@norm_class_zero_continuous_at R A A N N hN hN setT (fun y => dp y n)
    x (norm_class_continuous hDP) Logic.I).
move=> e he.
have [j hj] := hSeries e he.
exists j=> n hn x hx.
have hx1 : N x <= 1 by apply: ltW; move: hx; rewrite /U /= subr0.
rewrite subr0 (real_seminorm_subtract hN.1).
exact (hj n.+1 (leq_trans hn (leqnSn n)) x hx1).
Qed.
End ExponentialPolynomials.
