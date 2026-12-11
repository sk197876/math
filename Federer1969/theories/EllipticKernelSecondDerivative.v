(** Federer (1969), 5.2.11, p. 548: the derivatives of
      H_v(x) = int_{O*(m,1)} G[xi(x)] S_xi^(-1)(v) dH^(m-1) xi
    for 0 <> x in R^m, each xi in O*(m,1) being represented by the unit
    vector u with xi(x) = x . u. Differentiating under the integral sign
    (2.4.9, p. 85, in the form of SphereProfileDerivative.v) gives
      D_i' H_v(y) = int G'(y . u) u_i' S_u^(-1)(v) dH^(m-1) u,
      D_i D_i' H_v(x) = int G''(x . u) u_i u_i' S_u^(-1)(v) dH^(m-1) u
    for x, y <> 0. For m even G'' = log|.| is unbounded near 0, and the
    differentiation uses the logarithmic majorant of
    EllipticKernelLogEstimate.v. The symbol S is strongly elliptic. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP EuclideanInnerProduct CoordinateProjection InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates LinearBasis RealNormUP
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormPartialDerivative NormedCurveDerivativeUP
  NormIteratedDirectionalUP CompleteMetricUP VectorDaniellHypotheses
  EuclideanOwnNormSeparable FiniteNormMetricPolish HausdorffMeasure
  PartialFunctionUP PartialFunctionBasic MeasureVectorIntegralUP
  SphereIntegralKernel SymmetricForms EllipticSystemForms
  EllipticSymbolOperator EllipticSymbolProfile EllipticKernelProfile
  EllipticKernelH EllipticKernelLogEstimate SphereProfileDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelSecondDerivative.
Variable R : realType.
Variables m k : nat.
Hypothesis hm : (0 < m)%N.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation Ym := (real_norm_metric_space hNY).
Local Notation Hm := (@hausdorff_measure R (inner_metric_space hX) (m - 1)).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation e := (@coordinate_basis R m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation nonzero := (fun s : R^o => is_true (s != 0)).
Variable A : S_m H R^o 2.
Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.
Variable odd : bool.
Local Notation G j := (elliptic_kernel_profile odd j).
Local Notation T v := (fun u : X => elliptic_symbol_inv A u v).

Let hYs : is_separable_normed_space hNY := euclidean_own_norm_separable R k.
Let hYc : is_complete_metric_space Ym :=
  @finite_norm_metric_complete R Y _ hNY k _ (@coordinate_basisP R k).

(** Source for [elliptic_profile_class_zero]: G, G' and G'' are
    continuous on R ~ {0}, Federer 5.2.11, p. 548. *)
Lemma elliptic_profile_class_zero (j : nat) : (j <= 2)%N ->
  norm_class_zero abs abs nonzero (fun s : R^o => (G j s : R^o)).
Proof.
have [h1 h0] := profile_scalar_class (@kernel_profile_derivative R odd)
  (@kernel_profile_second_class R odd).
case: j=> [|[|[|//]]] _.
- exact: (norm_class_continuous h0).
- exact: (norm_class_continuous h1).
- exact: (norm_class_continuous (@kernel_profile_second_class R odd)).
Qed.

(** Source for [elliptic_profile_bounds]: Federer 5.2.11, p. 548, the
    bounds |G_(j+1)(s)| <= C (1 + |log|s||) and
    |G_j(s) - G_j(0)| <= C |s| (1 + |log|s||) for |s| <= rho, j < 2. *)
Lemma elliptic_profile_bounds (j : nat) : (j < 2)%N ->
  forall rho : R, 0 <= rho -> exists C, 0 <= C /\
  forall s : R, `|s| <= rho ->
  `|G j.+1 s| <= C * log_weight s /\
  `|G j s - G j 0| <= C * (`|s| * log_weight s).
Proof.
move=> hj rho hr; exists (1 + rho + rho ^+ 2); split.
  by rewrite addr_ge0 ?sqr_ge0 //; lra.
exact: elliptic_profile_log_bounds.
Qed.

Lemma elliptic_profile_derivative (j : nat) : (j < 2)%N ->
  forall s, s != 0 ->
  @has_normed_curve_derivative R R^o abs (G j) s (G j.+1 s).
Proof. by move=> hj s hs; exact: elliptic_profile_curve_derivative. Qed.

(** Source for [symbol_inverse_class_zero]: [u |-> S_u^(-1)(v)] is
    continuous on R^m ~ {0}, Federer 5.2.11, p. 548. *)
Lemma symbol_inverse_class_zero (v : Y) :
  norm_class_zero N NY punctured (T v).
Proof.
exact: (norm_class_continuous (elliptic_symbol_inverse_class hc v 0)).
Qed.

(** Source for [federer_5_2_11_kernel_first_partial]: Federer 5.2.11,
    p. 548: for y <> 0
      D_i' H_v(y) = int_{S^(m-1)} G'(y . u) u_i' S_u^(-1)(v) dH^(m-1) u,
    the integral existing. *)
Theorem federer_5_2_11_kernel_first_partial (v : Y) (y : X) (i' : 'I_m) :
  y != 0 ->
  is_measure_vector_integral Hm
    (partial_function_total (fun u => (sphere_kernel_integrand (G 1)
      (fun u => u i' *: elliptic_symbol_inv A u v) y u : Ym)))
    (sphere_kernel hNY (G 1) (fun u => u i' *: elliptic_symbol_inv A u v) y) /\
  has_norm_partial_derivative NY (elliptic_kernel A odd v) y i'
    (sphere_kernel hNY (G 1) (fun u => u i' *: elliptic_symbol_inv A u v) y).
Proof.
move=> hy.
have := sphere_profile_partial hm hYs hYc
  (elliptic_profile_class_zero (j := 0) isT)
  (elliptic_profile_class_zero (j := 1) isT)
  (elliptic_profile_derivative (j := 0) isT)
  (elliptic_profile_bounds (j := 0) isT) (symbol_inverse_class_zero v) i' hy.
by rewrite /elliptic_kernel.
Qed.

(** Source for [elliptic_kernel_hessian_value]: the value
      int_{S^(m-1)} G''(x . u) u_i u_i' S_u^(-1)(v) dH^(m-1) u
    of D_i D_i' H_v(x) in Federer 5.2.11, p. 548. *)
Definition elliptic_kernel_hessian_value (v : Y) (i i' : 'I_m) (x : X) : Y :=
  sphere_kernel hNY (G 2)
    (fun u => u i *: (u i' *: elliptic_symbol_inv A u v)) x.

(** Source for [federer_5_2_11_kernel_second_partial]: Federer 5.2.11,
    p. 548: for x <> 0
      D_i D_i' H_v(x) = int_{S^(m-1)} G''(x . u) u_i u_i' S_u^(-1)(v)
        dH^(m-1) u,
    the integral existing; D_i D_i' H_v(x) is the iterated directional
    derivative of 3.1.11, p. 223. *)
Theorem federer_5_2_11_kernel_second_partial (v : Y) (x : X)
    (i i' : 'I_m) : x != 0 ->
  is_measure_vector_integral Hm
    (partial_function_total (fun u => (sphere_kernel_integrand (G 2)
      (fun u => u i *: (u i' *: elliptic_symbol_inv A u v)) x u : Ym)))
    (elliptic_kernel_hessian_value v i i' x) /\
  has_norm_iterated_directional NY punctured (elliptic_kernel A odd v)
    [:: e i; e i'] x (elliptic_kernel_hessian_value v i i' x).
Proof.
move=> hx.
have hW := sphere_coordinate_field_class_zero hNY i'
  (symbol_inverse_class_zero v).
have [hI hP] := sphere_profile_partial hm hYs hYc
  (elliptic_profile_class_zero (j := 1) isT)
  (elliptic_profile_class_zero (j := 2) isT)
  (elliptic_profile_derivative (j := 1) isT)
  (elliptic_profile_bounds (j := 1) isT) hW i hx.
split; first exact: hI.
have hInt z : z != 0 -> norm_domain_interior N punctured z.
  move=> hz; exists (N z); split; first by rewrite inner_norm_gt0.
  move=> h hh; apply/negP=> /eqP hzh.
  have hE : h = - z by rewrite -[RHS]addr0 -hzh addKr.
  by move: hh; rewrite hE inner_normN ltxx.
have h0 z : punctured z -> has_norm_iterated_directional NY punctured
    (elliptic_kernel A odd v) [::] z (elliptic_kernel A odd v z).
  by move=> hz; split.
have h1 z : punctured z -> has_norm_iterated_directional NY punctured
    (elliptic_kernel A odd v) [:: e i'] z
    (sphere_kernel hNY (G 1) (fun u => u i' *: elliptic_symbol_inv A u v) z).
  move=> hz.
  have [_ hd] := federer_5_2_11_kernel_first_partial v i' hz.
  exact: (iterated_partial_step hNY h0 (hInt z hz) hd).
exact: (iterated_partial_step hNY h1 (hInt x hx) hP).
Qed.
End KernelSecondDerivative.
