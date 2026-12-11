(** Federer (1969), 5.2.11, p. 548: the law of the elementary solution E
    for m = 2: for 0 <> x in R^2 and 0 < t,
      E(t x) = E(x) + c(2)^(-1) log(t) int_{O*(2,1)} S_xi^(-1) dH^1 xi,
    each xi in O*(2,1) being represented by the unit vector u with
    xi(x) = x . u, as in the definition of H_v, and c(2) being the
    constant of John's formula (5.2.10, p. 546).
    Divergence (erratum): the printed formula omits the factor c(2)^(-1).
    With E = c(2)^(-1) Lap H and
      Lap H_v(x) = int_{S^1} log|x . u| S_u^(-1)(v) dH^1 u
    (federer_5_2_11_H_laplacian), log|t x . u| = log t + log|x . u| off
    the H^1 null set {u : x . u = 0} gives the factor c(2)^(-1); for
    k = 1 and Y = Lap, E(x) = (2 pi)^(-1) log|x| while
    int_{S^1} S_u^(-1) dH^1 u = 2 pi, so the factor cannot be dropped. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP EuclideanInnerProduct CoordinateProjection InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates LinearBasis RealNormUP
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormIteratedDirectionalUP CompleteMetricUP VectorDaniellHypotheses
  EuclideanOwnNormSeparable FiniteNormMetricPolish HausdorffMeasure
  MeasureUP MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  PartialFunctionBasic MeasurableFunctionUP MeasureVectorIntegralUP
  MeasureVectorIntegralAlmostEquality SummableRealFunctionUP
  TotalVectorIntegralFiniteSum TotalVectorIntegralArithmetic
  EuclideanCoordinateTopology RealExponentialSealed RealExponentialLaws
  SphereIntegralKernel SphereProfileDerivative SphereIntegralMomentForm
  EssentialHomogeneityUP SymmetricForms EllipticSystemForms
  EllipticSymbolOperator EllipticSymbolProfile EllipticSymbolInverse
  EllipticKernelProfile EllipticKernelH LaplacianOperator
  EllipticKernelSecondDerivative EllipticKernelOperator CoordinatePartials
  EllipticElementarySolution EllipticSolutionLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SolutionLogarithm.
Variable R : realType.
Variables m k : nat.
Hypothesis hm2 : m = 2%N.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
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
Local Notation nonzero := (fun s : R^o => is_true (s != 0)).
Local Notation vtot f := (partial_function_total (fun u => (f u : Ym))).
Local Notation vb := (@coordinate_basis R k).
Local Notation log := (@RealExponential.logarithm R).
Variable A : S_m H R^o 2.
Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.
Local Notation T v := (fun u : X => elliptic_symbol_inv A u v).
Local Notation K v :=
  (sphere_kernel hNY (elliptic_kernel_profile false 2) (T v)).
Local Notation E := (elliptic_solution A).

Let hm : (0 < m)%N.
Proof. by rewrite hm2. Qed.

Let hodd : odd m = false.
Proof. by rewrite hm2. Qed.

Let hj : elliptic_solution_order m = 1%N.
Proof. by rewrite /elliptic_solution_order hm2. Qed.

Let hYs : is_separable_normed_space hNY := euclidean_own_norm_separable R k.
Let hYc : is_complete_metric_space Ym :=
  @finite_norm_metric_complete R Y _ hNY k _ (@coordinate_basisP R k).

Let constant_profile_class_zero :
  norm_class_zero (fun s : R^o => `|s|) (fun s : R^o => `|s|) nonzero
    (fun _ : R^o => (1 : R^o)).
Proof.
move=> a ha; split.
  exists `|a|; split; first by rewrite normr_gt0.
  move=> h hh; apply/negP=> /eqP hah.
  have hE : h = - a by rewrite -[RHS]addr0 -hah addKr.
  by move: hh; rewrite hE normrN ltxx.
by move=> e he; exists 1; split=> // h _ _; rewrite subrr normr0.
Qed.

(** Source for [sphere_symbol_inverse_integral]: Federer 5.2.11, p. 548,
    and 2.4.12, p. 87: int_{S^1} S_u^(-1)(y) dH^1 u exists, the integrand
    being continuous on S^1. *)
Lemma sphere_symbol_inverse_integral (y : Y) :
  exists I : Y, is_measure_vector_integral Hm (vtot (cut (T y))) I.
Proof.
have hW := symbol_inverse_class_zero hc y.
have [B [hB hWB]] := sphere_field_bounded hNY hW.
apply: (sphere_dominated_integral hYs hYc (g := cut (fun _ => B))).
- have h := sphere_profile_measurable hYs 0 constant_profile_class_zero hW.
  move: h; congr (is_measure_measurable_function _ (partial_function_total _)).
  apply: funext=> u; rewrite /sphere_kernel_integrand.
  by case: pselect=> [hu|hu] //; rewrite scale1r.
- exact: sphere_constant_summable hm B.
move=> u; case: pselect=> hu; first exact: hWB.
by rewrite (real_seminorm_zero hNY.1).
Qed.

(** Source for [laplacian_kernel_dilation]: Federer 5.2.11, p. 548:
    for m = 2, x <> 0 and 0 < t,
      Lap H_v(t x) = Lap H_v(x) + log(t) int_{S^1} S_u^(-1)(v) dH^1 u,
    since log|t x . u| = log t + log|x . u| unless x . u = 0, and
    {u in S^1 : x . u = 0} is H^1 null. *)
Lemma laplacian_kernel_dilation (v : Y) (x : X) (t : R) (I : Y) :
  x != 0 -> 0 < t -> is_measure_vector_integral Hm (vtot (cut (T v))) I ->
  K v (t *: x) = K v x + log t *: I.
Proof.
move=> hx ht hI.
have [hK _] := federer_5_2_11_H_laplacian hm hc false v.
have hs := total_vector_integral_add hH (hK x hx)
  (total_vector_integral_scale hH (log t) hI).
apply: sphere_kernelE.
apply: (measure_vector_integral_almost_equal hH hs).
rewrite /measure_almost_equal /measure_almost_everywhere.
rewrite partial_function_total_agreement.
apply: (measure_null_subset hH _ (sphere_hyperplane_null hx)).
move=> u hu; apply: contrapT=> hZ; apply: hu=> /=.
rewrite /sphere_kernel_integrand; case: pselect=> hS; last first.
  by rewrite scaler0 addr0.
have hd : 0 < `|dot x u| by rewrite normr_gt0; apply/eqP=> h0; apply: hZ.
rewrite (bilZl (inner_bilinear hX)) /= normrM (gtr0_norm ht).
by rewrite real_logarithm_product // scalerDl addrC.
Qed.

(** Source for [laplacian_words_kernel]: Federer 5.2.11, p. 548: for
    m = 2, sum_(w in Lap words) D_w H_v(x) = Lap H_v(x) for x <> 0. *)
Lemma laplacian_words_kernel (v : Y) (x : X) : x != 0 ->
  \sum_(w <- laplacian_words m (elliptic_solution_order m))
    coordinate_partials NY (elliptic_kernel A (odd m) v) w x = K v x.
Proof.
move=> hx; rewrite hj hodd.
have [h [hLap hIt]] := elliptic_kernel_iterated_laplacian hc false v 1.
have [_ hL2] := federer_5_2_11_H_laplacian hm hc false v.
by rewrite (hIt x hx) (laplacian_unique hLap hL2 hx).
Qed.

(** Source for [federer_5_2_11_solution_logarithmic]: Federer 5.2.11,
    p. 548: for m = 2, 0 <> x in R^2 and 0 < t,
      E(t x)(y) = E(x)(y) + c(2)^(-1) log(t) int_{S^1} S_u^(-1)(y) dH^1 u,
    the integral existing. The printed formula lacks the factor
    c(2)^(-1) (see the header). *)
Theorem federer_5_2_11_solution_logarithmic (y : Y) (x : X) (t : R) :
  x != 0 -> 0 < t ->
  exists I : Y, is_measure_vector_integral Hm (vtot (cut (T y))) I /\
    E (t *: x) y = E x y + ((john_constant R m)^-1 * log t) *: I.
Proof.
move=> hx ht.
have htx := kernel_positive_dilation_nonzero hN hx ht.
have [Il hIl] := choice (fun l : 'I_k => sphere_symbol_inverse_integral (vb l)).
exists (\sum_(l < k) dotY y (vb l) *: Il l); split.
  have hs := total_vector_integral_sequence_sum hH (index_enum 'I_k)
    (fun l => total_vector_integral_scale hH (dotY y (vb l)) (hIl l)).
  move: hs; congr (is_measure_vector_integral _ (partial_function_total _) _).
  apply: funext=> u /=; case: pselect=> hu; last first.
    by rewrite big1 // => l _; rewrite scaler0.
  rewrite -[in RHS](euclidean_coordinate_expansion y) linear_sum.
  by apply: eq_bigr=> l _; rewrite linearZ euclidean_inner_basis.
rewrite !elliptic_solutionE -scalerA -scalerDr; congr (_ *: _).
rewrite scaler_sumr -big_split; apply: eq_bigr=> l _ /=.
rewrite (laplacian_words_kernel _ htx) (laplacian_words_kernel _ hx).
rewrite (laplacian_kernel_dilation hx ht (hIl l)) scalerDr.
by rewrite !scalerA mulrC.
Qed.
End SolutionLogarithm.
