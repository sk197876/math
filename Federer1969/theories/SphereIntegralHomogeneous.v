(** Federer (1969), 5.2.9, p. 545, last sentence: if beta = 0 or
    lambda is an even integer, the kernel
      K(x) = int_{S^(m-1)} phi(x . u) T(u) dH^(m-1) u
    is essentially homogeneous of degree lambda in the sense of 5.2.7,
    p. 541. For t > 0 and x <> 0,
      K(t x) = t^lambda [K(x) + log t P(x)],
      P(x) = int_{S^(m-1)} beta |x . u|^lambda T(u) dH^(m-1) u,
    since phi(t s) = t^lambda (phi(s) + log t beta |s|^lambda) for
    s <> 0 and {u in S^(m-1) : x . u = 0} is H^(m-1) null; P = 0 if
    beta = 0, and P is a homogeneous polynomial function of degree
    lambda if lambda is an even integer. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness Bilinear NormClassOneUP NormRegularity CompleteMetricUP
  VectorDaniellHypotheses HausdorffMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureAlmostEquality PartialFunctionUP
  PartialFunctionBasic MeasureVectorIntegralUP
  MeasureVectorIntegralAlmostEquality TotalVectorIntegralArithmetic RealPower
  RealPowerNaturalHausdorff RealExponentialSealed HomogeneousPolynomialFunctions
  EssentialHomogeneityUP SphereIntegralProfile SphereIntegralKernel
  SphereIntegralMomentForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HomogeneousSucc.
Variable R : realType.
Variable n : nat.
Local Notation m := n.+1.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation M := (inner_metric_space ip).
Local Notation H := (@hausdorff_measure R M (m - 1)).
Local Notation hH := (@hausdorff_measure_is_measure R M (m - 1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation log := (@RealExponential.logarithm R).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).
Hypothesis hVs : is_separable_normed_space hNV.
Hypothesis hVc : is_complete_metric_space Vm.
Variables lambda alpha beta : R.
Variable phi : R -> R.
Hypothesis hphi :
  forall s, s != 0 -> phi s = kernel_profile lambda alpha beta s.
Variable T : X -> V.
Hypothesis hT : norm_class_all_orders hN hNV punctured T.

(** Source for [kernel_dilation_law]: Federer 5.2.9, p. 545. If
    K(x) and P(x) are the integrals of phi(x . u) T(u) and
    beta |x . u|^lambda T(u) over S^(m-1) for x <> 0, then
    K(t x) = t^lambda (K(x) + log t P(x)) for t > 0 and x <> 0. *)
Lemma kernel_dilation_law (K P : X -> V) :
  (forall x, x != 0 -> is_measure_vector_integral H
    (partial_function_total (fun u =>
      (sphere_kernel_integrand phi T x u : Vm))) (K x)) ->
  (forall x, x != 0 -> is_measure_vector_integral H
    (partial_function_total (fun u => (sphere_kernel_integrand
      (fun s => beta * real_power `|s| lambda) T x u : Vm))) (P x)) ->
  forall t x, 0 < t -> x != 0 ->
    K (t *: x) = real_power t lambda *: (K x + log t *: P x).
Proof.
move=> hK hP t x ht hx.
have htx : t *: x != 0 by rewrite scaler_eq0 negb_or gt_eqF.
have hS1 := @total_vector_integral_scale R _ V NV hNV H hH _ _ (log t)
  (hP x hx).
have hS2 := @total_vector_integral_add R _ V NV hNV H hH _ _ _ _ (hK x hx)
  hS1.
have hS3 := @total_vector_integral_scale R _ V NV hNV H hH _ _
  (real_power t lambda) hS2.
apply: (measure_vector_integral_unique (hK _ htx)).
apply: (@measure_vector_integral_almost_equal R _ V NV hNV H hH _ _ _ hS3).
apply/measure_almost_equal_total.
apply: (@measure_null_subset R _ H hH _ _ _ (sphere_hyperplane_null hx)).
move=> u /= hne.
have hu : S u.
  apply: contrapT=> hu; apply: hne; rewrite /sphere_kernel_integrand.
  case: pselect=> [hSu|hSu]; first by case: hu.
  by rewrite scaler0 addr0 scaler0.
split=> //; apply: contrapT=> hdu; apply: hne.
have hdu' : dot x u != 0 by apply/eqP.
have hd : dot (t *: x) u = t * dot x u by rewrite (bilZl (inner_bilinear ip)).
rewrite /sphere_kernel_integrand; case: pselect=> [hSu|hSu]; last by case: hSu.
have htd : t * dot x u != 0 by rewrite mulf_neq0 // gt_eqF.
rewrite hd (hphi htd) (hphi hdu') (kernel_profile_dilation _ _ _ ht hdu').
by rewrite scalerA -scalerDl scalerA.
Qed.

(** Source for [kernel_logarithmic_part]: Federer 5.2.9, p. 545. If
    beta = 0 or lambda = 2k with k a natural number, then there is a
    logarithmic polynomial P of degree lambda (5.2.7, p. 541) with
      P(x) = int_{S^(m-1)} beta |x . u|^lambda T(u) dH^(m-1) u
    for x <> 0. *)
Lemma kernel_logarithmic_part (K : X -> V) :
  (forall x, x != 0 -> is_measure_vector_integral H
    (partial_function_total (fun u =>
      (sphere_kernel_integrand phi T x u : Vm))) (K x)) ->
  (beta = 0 \/ exists k : nat, lambda = (2 * k)%:R) ->
  exists P : X -> V, kernel_logarithmic_polynomial lambda P /\
    forall x, x != 0 -> is_measure_vector_integral H
      (partial_function_total (fun u => (sphere_kernel_integrand
        (fun s => beta * real_power `|s| lambda) T x u : Vm))) (P x).
Proof.
move=> hK [hb|[k hk]].
  exists (fun _ => 0); split; first by left.
  move=> x hx.
  have h0 := @total_vector_integral_scale R _ V NV hNV H hH _ _ 0 (hK x hx).
  rewrite scale0r in h0.
  have hEq : (fun u => 0 *: sphere_kernel_integrand phi T x u) =
      sphere_kernel_integrand (fun s => beta * real_power `|s| lambda) T x.
    apply: funext=> u; rewrite /sphere_kernel_integrand hb.
    by case: pselect=> [hSu|hSu]; rewrite ?scale0r ?mul0r ?scale0r ?scaler0.
  by rewrite -hEq.
pose d := (2 * k)%N.
have hT0 : norm_class_zero N NV punctured T := norm_class_continuous (hT 0%N).
exists (fun x => beta *: sphere_moment_form hNV T [tuple x | _ < d]); split.
  right; exists d; split; first exact: hk.
  exact: (sphere_moment_polynomial hVs hVc hT0 d beta).
move=> x hx.
have hI := @total_vector_integral_scale R _ V NV hNV H hH _ _ beta
  (sphere_moment_form_spec hVs hVc hT0 [tuple x | _ < d]).
have hEq : (fun u => beta *: (sphere_moment_weight [tuple x | _ < d] u *: T u))
    = sphere_kernel_integrand (fun s => beta * real_power `|s| lambda) T x.
  apply: funext=> u; rewrite /sphere_kernel_integrand /sphere_moment_weight.
  case: pselect=> [hSu|hSu]; last by rewrite scale0r scaler0.
  rewrite sphere_moment_monomial_diagonal scalerA hk.
  rewrite (real_power_natural_exponent _ (normr_ge0 _)).
  by rewrite /d /= [in RHS]exprM (real_normK (num_real _)) -exprM.
by rewrite -hEq.
Qed.

(** Source for [sphere_kernel_homogeneous_succ]: Federer 5.2.9,
    p. 545, for m >= 1 and lambda = 2k with k a natural number. *)
Theorem sphere_kernel_homogeneous_succ (K : X -> V) :
  (forall x, x != 0 -> is_measure_vector_integral H
    (partial_function_total (fun u =>
      (sphere_kernel_integrand phi T x u : Vm))) (K x)) ->
  (beta = 0 \/ exists k : nat, lambda = (2 * k)%:R) ->
  is_essentially_homogeneous_kernel N lambda K.
Proof.
move=> hK hcase.
have [P [hP hPI]] := kernel_logarithmic_part hK hcase.
apply: (essentially_homogeneous_kernel_of_dilation hN hP)=> t x ht hx.
exact: (kernel_dilation_law hK hPI ht hx).
Qed.
End HomogeneousSucc.

Section Federer529Homogeneous.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m - 1)).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation log := (@RealExponential.logarithm R).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).

(** Source for [federer_5_2_9_homogeneous]: Federer 5.2.9, p. 545,
    last sentence. Under the hypotheses of 5.2.9, if beta = 0 or
    lambda is an even integer, then every K with
      K(x) = int_{S^(m-1)} phi(x . u) T(u) dH^(m-1) u     for x <> 0
    is essentially homogeneous of degree lambda (5.2.7, p. 541). *)
Theorem federer_5_2_9_homogeneous (lambda alpha beta : R) (phi : R -> R)
    (T K : X -> V) :
  is_separable_normed_space hNV -> is_complete_metric_space Vm ->
  -1 < lambda ->
  (forall s, s != 0 ->
    phi s = real_power `|s| lambda * (alpha + beta * log `|s|)) ->
  norm_class_all_orders hN hNV punctured T ->
  (beta = 0 \/ exists k : int, lambda = (2 * k)%:~R) ->
  (forall x, x != 0 -> is_measure_vector_integral H
    (partial_function_total (fun u =>
      ((if pselect (N u = 1) then phi (dot x u) *: T u else 0) : Vm)))
    (K x)) ->
  is_essentially_homogeneous_kernel N lambda K.
Proof.
move=> hVs hVc hlambda hphi hT hcase hK.
have hcase' : beta = 0 \/ exists k : nat, lambda = (2 * k)%:R.
  case: hcase=> [hb|[k hk]]; first by left.
  right; case: k hk=> [k|k] hk.
    by exists k; rewrite hk -PoszM.
  have hm1 : ((-1 : int)%:~R : R) = -1 by rewrite mulrN1z.
  exfalso; move: hlambda; rewrite hk -hm1 ltr_int NegzE mulrN ltrN2.
  by rewrite -PoszM ltz_nat mulnS.
case: m T K hT hK=> [|n] T K hT hK.
  exists (fun _ => 0), K; split; first by left.
  split; first by move=> x; rewrite (euclidean_zero_dimension_trivial x) eqxx.
  by move=> x; rewrite (euclidean_zero_dimension_trivial x) eqxx.
exact: (@sphere_kernel_homogeneous_succ R n V NV hNV hVs hVc lambda alpha
  beta phi hphi T hT K hK hcase').
Qed.
End Federer529Homogeneous.
