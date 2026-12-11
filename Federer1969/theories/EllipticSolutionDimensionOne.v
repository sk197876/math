(** Federer (1969), 5.2.11, p. 548: for m = 1 the elementary solution is
      E(x) = 2^(-1) |x| S_(e_1)^(-1)        for 0 <> x in R.
    Here S^0 = {e_1, -e_1}, S_u = S_(e_1) for u in S^0 since S_u is
    quadratic in u, H^0(S^0) = 2 (3.2.13, p. 251, through
    H^(m-1)(S^(m-1)) = 2 Gamma(1/2)^m / Gamma(m/2)), and
      Lap H_v(x) = int_{S^0} |x . u| S_u^(-1)(v) dH^0 u
                 = beta_1(1,1) H^0(S^0) |x| S_(e_1)^(-1)(v),
    c(1) = H^0(S^0)^2 beta_1(1,1), so that
      E(x) = c(1)^(-1) Lap H(x) = H^0(S^0)^(-1) |x| S_(e_1)^(-1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP EuclideanInnerProduct CoordinateProjection InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates LinearBasis RealNormUP
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormIteratedDirectionalUP CompleteMetricUP VectorDaniellHypotheses
  HausdorffMeasure MeasureUP PartialFunctionUP PartialFunctionBasic
  MeasureVectorIntegralUP EuclideanCoordinateTopology EulerGamma
  EulerGammaHalfParameters ProjectionBeta LaplacianConvolutionCritical
  LaplacianProjectionSphere SphereIntegralKernel SymmetricForms
  EllipticSystemForms EllipticSymbolOperator EllipticSymbolProfile
  EllipticSymbolInverse EllipticKernelProfile EllipticKernelH
  LaplacianOperator EllipticKernelOperator EllipticKernelTrace
  CoordinatePartials EllipticElementarySolution EllipticSolutionLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [sphere_mass_dimension_one]: Federer 3.2.13, p. 251:
    H^0(S^0) = 2 Gamma(1/2) / Gamma(1/2) = 2. *)
Lemma sphere_mass_dimension_one (R : realType) : sphere_mass R 1 = 2.
Proof.
rewrite (@sphere_mass_gamma R 1 (ltn0Sn 0)) expr1.
have -> : euler_gamma (@positive_dimension_half R 1 (ltn0Sn 0)) =
    euler_gamma_half R.
  by apply: euler_gamma_congr; rewrite mulr1n.
by rewrite mulfK // gt_eqF //; exact: euler_gamma_positive.
Qed.

Section DimensionOne.
Variable R : realType.
Variables m k : nat.
Hypothesis hm1 : m = 1%N.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation N := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation Ym := (real_norm_metric_space hNY).
Local Notation S := ([set u : X | N u = 1]).
Local Notation Hm :=
  (@hausdorff_measure R (inner_metric_space hX) (m - 1)).
Local Notation vtot f := (partial_function_total (fun u => (f u : Ym))).
Local Notation vb := (@coordinate_basis R k).
Variable A : S_m H R^o 2.
Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.
Local Notation T v := (fun u : X => elliptic_symbol_inv A u v).
Local Notation G := (elliptic_kernel_profile true 2).
Local Notation E := (elliptic_solution A).

Let hm : (0 < m)%N.
Proof. by rewrite hm1. Qed.

Let hodd : odd m.
Proof. by rewrite hm1. Qed.

Let hj : elliptic_solution_order m = 1%N.
Proof. by rewrite /elliptic_solution_order hm1. Qed.

Local Notation i0 := (Ordinal hm).
Local Notation e1 := (@coordinate_basis R m i0).

Let ord_single (i : 'I_m) : i = i0.
Proof.
apply: val_inj=> /=; have := ltn_ord i; move: (val i)=> n.
by rewrite hm1; case: n.
Qed.

(** Source for [elliptic_symbol_dimension_one]: Federer 5.2.11, p. 547:
    for m = 1 and |u| = 1, S_u = u_1^2 S_(e_1) = S_(e_1). *)
Lemma elliptic_symbol_dimension_one (u : X) : S u ->
  elliptic_symbol A u = elliptic_symbol A e1.
Proof.
move=> hu; apply: funext=> y; rewrite !elliptic_symbol_decomposition.
apply: eq_bigr=> i _; apply: eq_bigr=> i' _; congr (_ *: _).
rewrite (ord_single i) (ord_single i') /coordinate_basis ffunE eqxx mulr1.
have h := inner_norm_sqr hX u.
rewrite (_ : N u = 1) // expr1n /euclidean_inner_product in h.
have hs : \sum_(i1 < m) u i1 * u i1 = u i0 * u i0.
  rewrite (bigD1 i0) //= big1 ?addr0 // => i1 hi1.
  by move: hi1; rewrite (ord_single i1) eqxx.
by rewrite h hs.
Qed.

Let symbol_inverse_constant (u : X) (v : Y) : S u -> T v u = T v e1.
Proof.
by move=> hu; rewrite /elliptic_symbol_inv (elliptic_symbol_dimension_one hu).
Qed.

(** Source for [laplacian_kernel_dimension_one]: Federer 5.2.11, p. 548:
    for m = 1 and x <> 0,
      sum_(w in Lap words) D_w H_v(x) = Lap H_v(x)
        = beta_1(1,1) H^0(S^0) |x| S_(e_1)^(-1)(v). *)
Lemma laplacian_kernel_dimension_one (v : Y) (x : X) : x != 0 ->
  \sum_(w <- laplacian_words m (elliptic_solution_order m))
    coordinate_partials NY (elliptic_kernel A (odd m) v) w x =
  elliptic_kernel_scalar true x *: T v e1.
Proof.
move=> hx; rewrite hj hodd.
have [h [hLap hIt]] := elliptic_kernel_iterated_laplacian hc true v 1.
have [hK hL2] := federer_5_2_11_H_laplacian hm hc true v.
rewrite (hIt x hx) (laplacian_unique hLap hL2 hx).
have [hK' _] := federer_5_2_11_H_operator hm hc true (T v e1).
have hE : (fun u => (sphere_kernel_integrand G (T v) x u : Ym)) =
    (fun u => (sphere_kernel_integrand G (fun _ => T v e1) x u : Ym)).
  apply: funext=> u; rewrite /sphere_kernel_integrand.
  by case: pselect=> hu //; rewrite symbol_inverse_constant.
have hI : is_measure_vector_integral Hm
    (vtot (sphere_kernel_integrand G (T v) x))
    (sphere_kernel hNY G (fun _ => T v e1) x).
  by rewrite hE; exact: hK' x hx.
rewrite (sphere_kernelE hI).
exact: (elliptic_kernel_scalar_vector hm hc true (T v e1) hx).
Qed.

(** Source for [federer_5_2_11_solution_dimension_one]: Federer 5.2.11,
    p. 548: for m = 1 and 0 <> x in R,
      E(x) = 2^(-1) |x| S_(e_1)^(-1). *)
Theorem federer_5_2_11_solution_dimension_one (x : X) (y : Y) : x != 0 ->
  E x y = (2^-1 * N x) *: elliptic_symbol_inv A e1 y.
Proof.
move=> hx; rewrite elliptic_solutionE.
have -> : \sum_(l < k) dotY y (vb l) *:
    \sum_(w <- laplacian_words m (elliptic_solution_order m))
      coordinate_partials NY (elliptic_kernel A (odd m) (vb l)) w x =
    elliptic_kernel_scalar true x *: T y e1.
  rewrite -[in RHS](euclidean_coordinate_expansion y) linear_sum scaler_sumr.
  apply: eq_bigr=> l _; rewrite laplacian_kernel_dimension_one //.
  by rewrite euclidean_inner_basis scalerA linearZ scalerA mulrC.
rewrite scalerA; congr (_ *: _).
have hS : sphere_mass R m = 2 by rewrite hm1 sphere_mass_dimension_one.
have hb := projection_beta_positive hm (lexx (1%:E : \bar R)).
have h0 : (m.-1)./2 = 0%N by rewrite hm1.
have h1 : (m.-1)`! = 1%N by rewrite hm1.
rewrite (elliptic_kernel_scalar_odd hm hx) (john_constant_odd R hodd).
rewrite (bool_irrelevance (odd_gt0 hodd) hm) h0 h1 hS expr0 !mul1r.
by field; rewrite gt_eqF.
Qed.
End DimensionOne.
