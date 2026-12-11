(** Federer (1969), 5.2.11, p. 548: the formulae
      L H_v(x) = int_{O*(m,1)} G''[xi(x)] v dH^(m-1) xi,
      Lap H_v(x) = int_{O*(m,1)} G''[xi(x)] S_xi^(-1)(v) dH^(m-1) xi
    for 0 <> x in R^m, each xi in O*(m,1) being represented by the unit
    vector u with xi(x) = x . u. They follow from the second derivatives
    of EllipticKernelSecondDerivative.v, the decomposition
    S_u = sum_(i, i') u_i u_i' B_(i, i') and S_u S_u^(-1) = 1, together
    with sum_i u_i^2 = 1 on S^(m-1). Bounded linear maps and finite sums
    commute with the integral (4.1.2, p. 347). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP EuclideanInnerProduct CoordinateProjection InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates LinearBasis RealNormUP
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormRegularityOperations NormOpenDomainLaws NormClassZeroComposition
  NormClassHigherRestriction NormPartialDerivative
  NormIteratedDirectionalUP CompleteMetricUP VectorDaniellHypotheses
  EuclideanOwnNormSeparable FiniteNormMetricPolish HausdorffMeasure
  PartialFunctionUP PartialFunctionBasic MeasureVectorIntegralUP
  SummableRealFunctionUP SummableRealArithmetic
  TotalVectorIntegralLinearImage TotalVectorIntegralFiniteSum
  SphereIntegralKernel SymmetricForms EllipticSystemForms
  EllipticSymbolOperator EllipticSymbolProfile EllipticSymbolInverse
  EllipticKernelProfile EllipticKernelH LaplacianOperator
  EllipticKernelLogEstimate SphereProfileDerivative
  EllipticKernelSecondDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereLogProfile.
Variable R : realType.
Variable m : nat.
Hypothesis hm : (0 < m)%N.
Local Notation X := (R_n R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hX).
Local Notation M := (inner_metric_space hX).
Local Notation Hm := (@hausdorff_measure R M (m - 1)).
Local Notation hH := (@hausdorff_measure_is_measure R M (m - 1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation cut F := (fun u : X => if pselect (S u) then F u else 0).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation nonzero := (fun s : R^o => is_true (s != 0)).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).
Hypothesis hVs : is_separable_normed_space hNV.
Hypothesis hVc : is_complete_metric_space Vm.

(** Source for [sphere_log_profile_integral]: Federer 2.4.12, p. 87,
    and 5.2.10, p. 546: for x <> 0 and psi = O(1 + |log|s||) near
    [-|x|, |x|], int_{S^(m-1)} psi(x . u) W(u) dH^(m-1) u exists. *)
Lemma sphere_log_profile_integral (psi : R -> R) (W : X -> V) (x : X) :
  norm_class_zero abs abs nonzero (fun s : R^o => (psi s : R^o)) ->
  norm_class_zero N NV punctured W ->
  (exists C, 0 <= C /\
    forall s, `|s| <= N x -> `|psi s| <= C * log_weight s) ->
  x != 0 ->
  exists d, is_measure_vector_integral Hm
    (partial_function_total (fun u =>
      (sphere_kernel_integrand psi W x u : Vm))) d.
Proof.
move=> hpsi hW [C [hC hCb]] hx.
have [b [hb hWb]] := sphere_field_bounded hNV hW.
apply: (sphere_dominated_integral hVs hVc
  (g := fun u => C * b * cut (fun u => log_weight (dot x u)) u)).
- exact: sphere_profile_measurable.
- by have := summable_real_scale hH (C * b) (sphere_log_weight_summable hm hx).
move=> u; rewrite /sphere_kernel_integrand.
case: (pselect (S u))=> hu; last by rewrite (real_seminorm_zero hNV.1) mulr0.
rewrite (real_seminorm_scale hNV.1) mulrAC.
apply: ler_pM; [exact: normr_ge0|exact: real_seminorm_nonnegative hNV.1 _| |
  exact: hWb].
exact: hCb (inner_dot_bound x hu).
Qed.

End SphereLogProfile.

Section KernelOperator.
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
Local Notation hN := (inner_norm_real_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation Ym := (real_norm_metric_space hNY).
Local Notation M := (inner_metric_space hX).
Local Notation Hm := (@hausdorff_measure R M (m - 1)).
Local Notation hH := (@hausdorff_measure_is_measure R M (m - 1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation cut F := (fun u : X => if pselect (S u) then F u else 0).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation nonzero := (fun s : R^o => is_true (s != 0)).
Local Notation vtot f := (partial_function_total (fun u => (f u : Ym))).
Variable A : S_m H R^o 2.
Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.
Variable odd : bool.
Local Notation G j := (elliptic_kernel_profile odd j).
Local Notation T v := (fun u : X => elliptic_symbol_inv A u v).
Local Notation B := (elliptic_symbol_block A).

Let hYs : is_separable_normed_space hNY := euclidean_own_norm_separable R k.
Let hYc : is_complete_metric_space Ym :=
  @finite_norm_metric_complete R Y _ hNY k _ (@coordinate_basisP R k).

Let nonzero_domain_interior (z : X) : z != 0 ->
  norm_domain_interior N punctured z.
Proof.
move=> hz; exists (N z); split; first by rewrite inner_norm_gt0.
move=> h hh; apply/negP=> /eqP hzh.
have hE : h = - z by rewrite -[RHS]addr0 -hzh addKr.
by move: hh; rewrite hE inner_normN ltxx.
Qed.

Let sphere_nonzero (u : X) : S u -> u != 0.
Proof.
move=> hu; apply/eqP=> h0; move: hu; rewrite /= h0 inner_norm0=> /eqP.
by rewrite eq_sym oner_eq0.
Qed.

(** Source for [sphere_kernel_block_image]: Federer 4.1.2, p. 347: a
    linear map L of R^k commutes with the integral defining
    int_{S^(m-1)} G''(x . u) W(u) dH^(m-1) u for x <> 0. *)
Lemma sphere_kernel_block_image (L : Hom Y Y) (W : X -> Y) (x : X) (d : Y) :
  norm_class_zero N NY punctured W -> x != 0 ->
  is_measure_vector_integral Hm (vtot (sphere_kernel_integrand (G 2) W x)) d ->
  is_measure_vector_integral Hm
    (vtot (sphere_kernel_integrand (G 2) (fun u => L (W u)) x)) (L d).
Proof.
move=> hW hx hd.
have hLW : norm_class_zero N NY punctured (fun u => L (W u)).
  have hL : norm_class_zero NY NY setT L.
    apply: (@norm_class_continuous _ _ _ _ _ hNY hNY _ _ 0).
    apply: norm_class_linear; last exact: endomorphism_bounded.
    by move=> y _; exact: norm_full_domain_interior.
  have hC := norm_class_zero_composition hW hL.
  by apply: (norm_class_zero_open_restriction _ nonzero_domain_interior hC).
have [C [hC hCb]] := elliptic_profile_bounds odd (j := 1) isT
  (inner_norm_nonnegative hX x).
have [d' hd'] := sphere_log_profile_integral hm hYs hYc
  (elliptic_profile_class_zero odd (j := 2) isT) hLW
  (ex_intro _ C (conj hC (fun s hs => (hCb s hs).1))) hx.
have hE : (fun u => sphere_kernel_integrand (G 2) (fun u => L (W u)) x u) =
    (fun u => L (sphere_kernel_integrand (G 2) W x u)).
  apply: funext=> u; rewrite /sphere_kernel_integrand.
  by case: (pselect (S u))=> hu; rewrite ?linearZ ?linear0.
move: hd'=> [hd1 _]; rewrite hE in hd1 *.
exact: total_vector_integral_linear_image hNY hNY Hm L _ _
  (endomorphism_bounded L) hd1 hd.
Qed.

(** Source for [elliptic_symbol_core_blocks]: Federer 5.2.11, p. 547:
    L f(x) = sum_(i, i') B_(i, i')(D_i D_i' f(x)). *)
Lemma elliptic_symbol_core_blocks (p : 'I_m -> 'I_m -> Y) :
  elliptic_symbol_core A p = \sum_(i < m) \sum_(i' < m) B i i' (p i i').
Proof.
rewrite /elliptic_symbol_core; apply: eq_bigr=> i _.
by rewrite exchange_big.
Qed.

Let operator_integrand (v : Y) (x u : X) :
  \sum_(i < m) \sum_(i' < m) sphere_kernel_integrand (G 2)
    (fun u => B i i' (u i *: (u i' *: T v u))) x u =
  sphere_kernel_integrand (G 2) (fun _ => v) x u.
Proof.
rewrite /sphere_kernel_integrand; case: (pselect (S u))=> hu; last first.
  by rewrite big1 // => i _; rewrite big1.
have [_ hS] := elliptic_symbol_inverse_spec hc (sphere_nonzero hu).
rewrite -[X in _ = _ *: X](hS v) elliptic_symbol_decomposition scaler_sumr.
apply: eq_bigr=> i _; rewrite scaler_sumr; apply: eq_bigr=> i' _.
by rewrite !linearZ /= scalerA.
Qed.

Let laplacian_integrand (v : Y) (x u : X) :
  \sum_(i < m) sphere_kernel_integrand (G 2)
    (fun u => u i *: (u i *: T v u)) x u =
  sphere_kernel_integrand (G 2) (T v) x u.
Proof.
rewrite /sphere_kernel_integrand; case: (pselect (S u))=> hu; last first.
  by rewrite big1.
have h1 : \sum_(i < m) u i * u i = 1.
  have h := inner_norm_sqr hX u.
  by rewrite (_ : N u = 1) // expr1n in h; rewrite h.
rewrite -scaler_sumr; congr (_ *: _).
rewrite (eq_bigr (fun i => (u i * u i) *: elliptic_symbol_inv A u v)).
  by rewrite -scaler_suml h1 scale1r.
by move=> i _; rewrite scalerA.
Qed.

(** Source for [federer_5_2_11_H_operator]: Federer 5.2.11, p. 548:
    for x <> 0
      L H_v(x) = int_{S^(m-1)} G''(x . u) v dH^(m-1) u,
    the integral existing; L is the operator of 5.2.11, p. 547. *)
Theorem federer_5_2_11_H_operator (v : Y) :
  (forall x, x != 0 -> is_measure_vector_integral Hm
    (vtot (sphere_kernel_integrand (G 2) (fun _ => v) x))
    (sphere_kernel hNY (G 2) (fun _ => v) x)) /\
  is_elliptic_operator_value A punctured (elliptic_kernel A odd v)
    (sphere_kernel hNY (G 2) (fun _ => v)).
Proof.
have hI x : x != 0 -> is_measure_vector_integral Hm
    (vtot (sphere_kernel_integrand (G 2) (fun _ => v) x))
    (\sum_(i < m) \sum_(i' < m)
      B i i' (elliptic_kernel_hessian_value A odd v i i' x)).
  move=> hx.
  have -> : (fun u => (sphere_kernel_integrand (G 2) (fun _ => v) x u : Ym))
      = (fun u => (\sum_(i < m) \sum_(i' < m) sphere_kernel_integrand (G 2)
        (fun u => B i i' (u i *: (u i' *: T v u))) x u : Ym)).
    by apply: funext=> u; rewrite operator_integrand.
  apply: (total_vector_integral_finite_sum (hN := hNY) hH)=> i.
  apply: (total_vector_integral_finite_sum (hN := hNY) hH)=> i'.
  have hW := sphere_coordinate_field_class_zero hNY i
    (sphere_coordinate_field_class_zero hNY i'
      (symbol_inverse_class_zero hc v)).
  exact: (sphere_kernel_block_image _ hW hx
    (federer_5_2_11_kernel_second_partial hm hc odd v i i' hx).1).
split; first by move=> x hx; rewrite (sphere_kernelE (hI x hx)); exact: hI.
split; first exact: (federer_5_2_11_kernel_class hc odd v 2).
move=> x hx; exists (fun i i' => elliptic_kernel_hessian_value A odd v i i' x).
split; last by rewrite elliptic_symbol_core_blocks (sphere_kernelE (hI x hx)).
move=> i i'.
exact: (federer_5_2_11_kernel_second_partial hm hc odd v i i' hx).2.
Qed.

(** Source for [federer_5_2_11_H_laplacian]: Federer 5.2.11, p. 548:
    for x <> 0
      Lap H_v(x) = int_{S^(m-1)} G''(x . u) S_u^(-1)(v) dH^(m-1) u,
    the integral existing. *)
Theorem federer_5_2_11_H_laplacian (v : Y) :
  (forall x, x != 0 -> is_measure_vector_integral Hm
    (vtot (sphere_kernel_integrand (G 2) (T v) x))
    (sphere_kernel hNY (G 2) (T v) x)) /\
  is_laplacian hNY punctured (elliptic_kernel A odd v)
    (sphere_kernel hNY (G 2) (T v)).
Proof.
have hI x : x != 0 -> is_measure_vector_integral Hm
    (vtot (sphere_kernel_integrand (G 2) (T v) x))
    (\sum_(i < m) elliptic_kernel_hessian_value A odd v i i x).
  move=> hx.
  have -> : (fun u => (sphere_kernel_integrand (G 2) (T v) x u : Ym))
      = (fun u => (\sum_(i < m) sphere_kernel_integrand (G 2)
        (fun u => u i *: (u i *: T v u)) x u : Ym)).
    by apply: funext=> u; rewrite laplacian_integrand.
  apply: (total_vector_integral_finite_sum (hN := hNY) hH)=> i.
  exact: (federer_5_2_11_kernel_second_partial hm hc odd v i i hx).1.
split; first by move=> x hx; rewrite (sphere_kernelE (hI x hx)); exact: hI.
split; first exact: (federer_5_2_11_kernel_class hc odd v 2).
move=> x hx; exists (fun i => elliptic_kernel_hessian_value A odd v i i x).
split; last by rewrite (sphere_kernelE (hI x hx)).
by move=> i; exact: (federer_5_2_11_kernel_second_partial hm hc odd v i i hx).2.
Qed.
End KernelOperator.
