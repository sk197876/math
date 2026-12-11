(** Federer (1969), 5.2.11, p. 548: the real function
      k(x) = int_{O*(m,1)} G''[xi(x)] dH^(m-1) xi       for 0 <> x in R^m
    with
      L H_v(x) = int_{O*(m,1)} G''[xi(x)] v dH^(m-1) xi = k(x) v.
    The integral is computed over S^(m-1), each xi in O*(m,1) being
    represented by the unit vector u with xi(x) = x . u (the transport is
    LaplacianProjectionDual.v). By 5.2.10, p. 546,
      k(x) = beta_1(m,1) H^(m-1)(S^(m-1)) |x|              if m is odd,
      k(x) = H^(m-1)(S^(m-1)) log|x| + c                    if m is even,
    with the constant c = int_{O*(m,1)} log|xi(e_1)| dH^(m-1) xi; these are
    the kernels of John's formulae (LaplacianJohnFormulae.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP EuclideanInnerProduct CoordinateProjection InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates LinearBasis RealNormUP
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormClassZeroArithmetic CompleteMetricUP VectorDaniellHypotheses
  EuclideanOwnNormSeparable FiniteNormMetricPolish HausdorffMeasure
  PartialFunctionUP PartialFunctionBasic MeasureIntegralUP
  SummableRealFunctionUP
  MeasureIntegralUniqueness MeasureSubsetIntegral MeasureVectorIntegralUP
  TotalVectorIntegralLinearImage ScalarVectorIntegralIdentification
  ScalarNormMetricCompleteness LocalUniquenessExample
  EuclideanHomInnerCharts EuclideanOrthogonalInvariantMeasures
  RealExponentialSealed ProjectionBeta LaplacianConvolutionCritical
  LaplacianProjectionSphere LaplacianProjectionDual
  SphereIntegralKernel SymmetricForms EllipticSystemForms
  EllipticSymbolOperator EllipticSymbolProfile EllipticSymbolInverse
  EllipticKernelProfile EllipticKernelH EllipticKernelLogEstimate
  SphereProfileDerivative EllipticKernelSecondDerivative
  EllipticKernelOperator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelScalar.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hR := (@scalar_absolute_value_norm R).

(** Source for [elliptic_kernel_scalar]: Federer 5.2.11, p. 548, the
    number int_{O*(m,1)} G''[xi(x)] dH^(m-1) xi, written as the integral
    int_{S^(m-1)} G''(x . u) dH^(m-1) u of 5.2.9, p. 545 (0 where the
    integral does not exist). *)
Definition elliptic_kernel_scalar (odd : bool) (x : X) : R :=
  sphere_kernel hR (elliptic_kernel_profile odd 2) (fun _ => (1 : R^o)) x.
End KernelScalar.

Section KernelScalarIntegral.
Variable R : realType.
Variable m : nat.
Hypothesis hm : (0 < m)%N.
Local Notation X := (R_n R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hX).
Local Notation M := (inner_metric_space hX).
Local Notation Hm := (@hausdorff_measure R M (m - 1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation cut F := (fun u : X => if pselect (S u) then F u else 0).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation N1 := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation HomX1 := (Hom X (R_n R 1)).
Local Notation MH := (inner_metric_space (@euclidean_hom_inner_productP R m 1)).
Local Notation HH := (@hausdorff_measure R MH (m - 1)).
Local Notation Ostar := (euclidean_orthogonal_projections R m 1).
Local Notation log := (@RealExponential.logarithm R).
Local Notation G odd j := (elliptic_kernel_profile odd j).

Let nonzero_point_interior (z : X) : z != 0 ->
  norm_domain_interior N punctured z.
Proof.
move=> hz; exists (N z); split; first by rewrite inner_norm_gt0.
move=> h hh; apply/negP=> /eqP hzh.
have hE : h = - z by rewrite -[RHS]addr0 -hzh addKr.
by move: hh; rewrite hE inner_normN ltxx.
Qed.

(** Source for [elliptic_kernel_scalar_integral]: Federer 5.2.11,
    p. 548: for x <> 0 the integral
    k(x) = int_{S^(m-1)} G''(x . u) dH^(m-1) u exists. *)
Lemma elliptic_kernel_scalar_integral (odd : bool) (x : X) : x != 0 ->
  is_measure_vector_integral Hm
    (partial_function_total (fun u => (sphere_kernel_integrand (G odd 2)
      (fun _ => (1 : R^o)) x u : real_norm_metric_space hR)))
    (elliptic_kernel_scalar odd x).
Proof.
move=> hx.
have hW : norm_class_zero N (fun t : R^o => `|t|) punctured
    (fun _ => (1 : R^o)).
  by apply: (norm_class_zero_constant hR)=> a ha; exact: nonzero_point_interior.
have [C [hC hCb]] := elliptic_profile_bounds odd (j := 1) isT
  (inner_norm_nonnegative hX x).
have [d hd] := sphere_log_profile_integral hm (scalar_norm_separable R)
  (@scalar_norm_metric_complete R)
  (elliptic_profile_class_zero odd (j := 2) isT) hW
  (ex_intro _ C (conj hC (fun s hs => (hCb s hs).1))) hx.
by rewrite /elliptic_kernel_scalar (sphere_kernelE hd).
Qed.

(** Source for [elliptic_kernel_scalar_real]: Federer 5.2.11, p. 548:
    k(x) is the real integral int_{S^(m-1)} G''(x . u) dH^(m-1) u. *)
Lemma elliptic_kernel_scalar_real (odd : bool) (x : X) : x != 0 ->
  is_measure_integral Hm
    (real_total_integrand (cut (fun u => G odd 2 (dot x u))))
    (elliptic_kernel_scalar odd x)%:E.
Proof.
move=> hx; have h := scalar_vector_integral_identification
  (elliptic_kernel_scalar_integral odd hx).
move: h; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> u; rewrite /sphere_kernel_integrand.
by case: (pselect (S u))=> hu //=; exact: mulr1.
Qed.

Let profile_second_abs (odd : bool) (s : R) : G odd 2 `|s| = G odd 2 s.
Proof. by case: odd; rewrite /= normr_id. Qed.

(** Source for [elliptic_kernel_scalar_dual]: Federer 5.2.11, p. 548:
    k(x) = int_{O*(m,1)} G''[xi(x)] dH^(m-1) xi for x <> 0; here
    G''[xi(x)] = G''(|xi(x)|), since G'' is even. *)
Lemma elliptic_kernel_scalar_dual (odd : bool) (x : X) : x != 0 ->
  is_measure_subset_integral HH Ostar
    (real_total_integrand (fun xi : HomX1 => G odd 2 (N1 (xi x))))
    (elliptic_kernel_scalar odd x)%:E.
Proof.
move=> hx; apply: (dual_sphere_integral (phi := G odd 2)).
move: (elliptic_kernel_scalar_real odd hx).
congr (is_measure_integral _ (real_total_integrand _) _).
by apply: funext=> u; rewrite profile_second_abs.
Qed.

(** Source for [elliptic_kernel_scalar_odd]: Federer 5.2.10, p. 546, and
    5.2.11, p. 548: for m odd, k(x) = beta_1(m,1) H^(m-1)(S^(m-1)) |x|. *)
Lemma elliptic_kernel_scalar_odd (x : X) : x != 0 ->
  elliptic_kernel_scalar true x =
    @projection_beta R m 1 hm 1%:E * sphere_mass R m * N x.
Proof.
move=> hx.
have h1 := sphere_dot_abs_integral hm x.
have h2 : is_measure_integral Hm
    (real_total_integrand (cut (fun u => `|dot x u|)))
    (elliptic_kernel_scalar true x)%:E.
  by have := elliptic_kernel_scalar_real true hx.
by move: (measure_integral_unique h2 h1)=> [].
Qed.

(** Source for [elliptic_kernel_scalar_even]: Federer 5.2.10, p. 546,
    and 5.2.11, p. 548: for m even,
      k(x) = H^(m-1)(S^(m-1)) log|x| + c
    for x <> 0, where c = int_{O*(m,1)} log|xi(e_1)| dH^(m-1) xi. *)
Lemma elliptic_kernel_scalar_even : exists c0 : R,
  is_measure_subset_integral HH Ostar
    (real_total_integrand
      (fun xi : HomX1 => log (N1 (xi (coordinate_basis R (Ordinal hm))))))
    c0%:E /\
  forall x : X, x != 0 ->
    elliptic_kernel_scalar false x = sphere_mass R m * log (N x) + c0.
Proof.
have [c0 [h0 hc0]] := @federer_5_2_10_log_projection_integral R m hm.
exists c0; split=> // x hx.
have hd := elliptic_kernel_scalar_dual false hx.
have hE : (fun xi : HomX1 => G false 2 (N1 (xi x))) =
    (fun xi : HomX1 => log (N1 (xi x))).
  apply: funext=> xi /=; rewrite ger0_norm //.
  exact: inner_norm_nonnegative.
rewrite hE in hd.
by move: (measure_integral_unique hd (hc0 x hx))=> [].
Qed.
End KernelScalarIntegral.

Section KernelTrace.
Variable R : realType.
Variables m k : nat.
Hypothesis hm : (0 < m)%N.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation Ym := (real_norm_metric_space hNY).
Local Notation M := (inner_metric_space hX).
Local Notation Hm := (@hausdorff_measure R M (m - 1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation cut F := (fun u : X => if pselect (S u) then F u else 0).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation N1 := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation HomX1 := (Hom X (R_n R 1)).
Local Notation MH := (inner_metric_space (@euclidean_hom_inner_productP R m 1)).
Local Notation HH := (@hausdorff_measure R MH (m - 1)).
Local Notation Ostar := (euclidean_orthogonal_projections R m 1).
Local Notation log := (@RealExponential.logarithm R).
Variable A : S_m H R^o 2.
Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.
Variable odd : bool.
Local Notation G j := (elliptic_kernel_profile odd j).
Local Notation kappa := (elliptic_kernel_scalar odd).

Let scalar_multiple_linear (v : Y) : linear (fun a : R^o => a *: v).
Proof. by move=> a b d; rewrite scalerDl scalerA. Qed.

Let scalar_multiple_hom (v : Y) : Hom R^o Y :=
  @HomMap R R^o Y (fun a : R^o => a *: v)
    (introT (asboolP _) (scalar_multiple_linear v)).

Let scalar_multiple_bounded (v : Y) :
  norm_bounded_linear (fun t : R^o => `|t|) NY (scalar_multiple_hom v).
Proof.
exists (NY v); split; first exact: inner_norm_nonnegative.
by move=> t; rewrite /= (real_seminorm_scale hNY.1) mulrC.
Qed.

(** Source for [elliptic_kernel_scalar_vector]: Federer 5.2.11, p. 548:
    int_{S^(m-1)} G''(x . u) v dH^(m-1) u = k(x) v for x <> 0. *)
Lemma elliptic_kernel_scalar_vector (v : Y) (x : X) : x != 0 ->
  sphere_kernel hNY (G 2) (fun _ => v) x = kappa x *: v.
Proof.
move=> hx.
have [hI _] := federer_5_2_11_H_operator hm hc odd v.
have [hL1 _] := hI x hx.
have hE : (fun u => (sphere_kernel_integrand (G 2) (fun _ => v) x u : Ym)) =
    (fun u => (scalar_multiple_hom v
      (sphere_kernel_integrand (G 2) (fun _ => (1 : R^o)) x u) : Ym)).
  apply: funext=> u; rewrite /sphere_kernel_integrand /=.
  case: (pselect (S u))=> hu /=; last by rewrite scale0r.
  by congr (_ *: _); exact: (esym (mulr1 _)).
rewrite hE in hL1.
have h := total_vector_integral_linear_image (scalar_multiple_bounded v) hL1
  (elliptic_kernel_scalar_integral hm odd hx).
rewrite -hE in h.
exact: (sphere_kernelE h).
Qed.

(** Source for [federer_5_2_11_kernel_operator_scalar]: Federer 5.2.11,
    p. 548: for x <> 0
      L H_v(x) = int_{O*(m,1)} G''[xi(x)] v dH^(m-1) xi = k(x) v,
      k(x) = int_{O*(m,1)} G''[xi(x)] dH^(m-1) xi;
    here G''[xi(x)] = G''(|xi(x)|), since G'' is even. *)
Theorem federer_5_2_11_kernel_operator_scalar (v : Y) :
  (forall x, x != 0 -> is_measure_subset_integral HH Ostar
    (real_total_integrand (fun xi : HomX1 => G 2 (N1 (xi x))))
    (kappa x)%:E) /\
  is_elliptic_operator_value A punctured (elliptic_kernel A odd v)
    (fun x => kappa x *: v).
Proof.
split; first by move=> x hx; have := elliptic_kernel_scalar_dual hm odd hx.
have [_ [hC hL]] := federer_5_2_11_H_operator hm hc odd v.
split=> // x hx; have [p [hp hE]] := hL x hx.
by exists p; split=> //; rewrite -hE elliptic_kernel_scalar_vector.
Qed.

End KernelTrace.
