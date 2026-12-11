(** Federer (1969), 5.2.11, pp. 548-549: if chi : R^m -> R^k satisfies a
    Hölder condition and has compact support, then the convolution
      (chi * E)(x) = int E(w)(chi(x - w)) dL^m w
    exists, is of class 2, and L(chi * E) = chi.
    The proof is that of p. 549, carried out coordinatewise: with
    chi_l = chi . v_l and c = c(m) the constant of John's formulae,
      chi * E = c^(-1) sum_l Lap^j(chi_l * H_(v_l))
    by the definition of E, and L Lap^j(chi_l * H_(v_l)) = c chi_l v_l by
    elliptic_convolution_operator_value. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP InnerNormInequalities EuclideanInnerProduct
  CoordinateProjection InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormOpenDomainLaws
  NormIteratedDirectionalUP NormIteratedDirectionalLaws CompleteMetricUP
  VectorDaniellHypotheses EuclideanLebesgueDimensions MeasureUP
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP
  MeasureVectorIntegralUP TotalVectorIntegralFiniteSum
  FiniteNormMetricPolish EuclideanCoordinateMetric
  EuclideanCoordinateTopology LocalUniquenessExample
  ScalarNormMetricCompleteness RealPower EssentialKernelConvolutionUP
  SymmetricForms EllipticSystemForms EllipticSymbolOperator
  EllipticSymbolProfile EllipticKernelH LaplacianOperator CoordinatePartials
  ProjectionBeta LaplacianConvolutionCritical LaplacianConvolutionPower
  LaplacianJohnFormulae EllipticElementarySolution EllipticSolutionLaws
  IteratedDirectionalAlgebra EllipticConvolutionTools
  EllipticCoordinateDerivatives.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [john_constant_neq0]: Federer 5.2.10, p. 546: the
    constant c(m) of John's formulae is nonzero, since
    H^(m-1)(S^(m-1)) > 0 and beta_1(m, 1) > 0. *)
Lemma john_constant_neq0 (R : realType) (m : nat) : (0 < m)%N ->
  john_constant R m != 0.
Proof.
move=> hm; have hS0 : sphere_mass R m != 0.
  by rewrite gt_eqF //; exact: sphere_mass_positive.
have hF n : (n`!%:R : R) != 0 by rewrite pnatr_eq0 -lt0n fact_gt0.
have hN1 n : ((-1) ^+ n : R) != 0 by rewrite expf_neq0 // oppr_eq0 oner_eq0.
rewrite /john_constant; case: pselect=> [hodd|_].
  have hb := projection_beta_positive (odd_gt0 hodd) (lexx (1%:E : \bar R)).
  apply: mulf_neq0; last by rewrite gt_eqF.
  by apply: mulf_neq0; [exact: mulf_neq0 | exact: expf_neq0].
apply: mulf_neq0; last exact: expf_neq0.
apply: mulf_neq0; last exact: expf_neq0.
by apply: mulf_neq0; [|rewrite expf_neq0 // pnatr_eq0].
Qed.

Section ConvolutionSolution.
Variable R : realType.
Variables m k : nat.
Hypothesis hm : (0 < m)%N.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation N := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation vb := (@coordinate_basis R k).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation j := (elliptic_solution_order m).
Local Notation W := (laplacian_words m j).
Variable A : S_m H R^o 2.
Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.
Local Notation E := (elliptic_solution A).
Local Notation P v s :=
  (coordinate_partials NY (elliptic_kernel A (odd m) v) s).
Local Notation core := (elliptic_symbol_core A).
Local Notation L g h := (is_elliptic_operator_value A setT g h).
Local Notation B0 := (fun (a : R^o) (y : Y) => a *: y).
Local Notation ev := (fun (y : Y) (T : Hom Y Y) => T y).
Local Notation cJ := (john_constant R m).

Let hSepY := @finite_norm_metric_separable R Y NY hNY k vb
  (@coordinate_basisP R k).

Let scale_linear (a : R) : linear (fun y : Y => a *: y).
Proof. by move=> b y z; rewrite scalerDr !scalerA mulrC. Qed.

Let scale_bound (a : R) (y : Y) : NY (a *: y) <= `|a| * NY y.
Proof. by rewrite inner_normZ. Qed.

Let dot_sub (y z : Y) (l : 'I_k) :
  dotY (y - z) (vb l) = dotY y (vb l) - dotY z (vb l).
Proof. by rewrite !euclidean_inner_basis !ffunE. Qed.

(** Source for [elliptic_operator_value_combination]: Federer 5.2.11,
    p. 547: L is linear, L(a sum_i g_i) = a sum_i L g_i. *)
Lemma elliptic_operator_value_combination (I : eqType) (r : seq I) (a : R)
    (g h : I -> X -> Y) :
  (forall i, i \in r -> L (g i) (h i)) ->
  L (fun x => a *: \sum_(i <- r) g i x) (fun x => a *: \sum_(i <- r) h i x).
Proof.
move=> hg; split.
  apply: norm_class_scale; elim: r hg=> [|i r IH] hg.
    have := @norm_class_constant R X Y N NY (inner_norm_real_norm hX) hNY setT
      0 2 (fun x _ => norm_full_domain_interior N x).
    by congr (norm_class _ _ _ _ _); apply: funext=> x; rewrite big_nil.
  have := norm_class_add (hg i (mem_head _ _)).1
    (IH (fun i' hi' => hg i' (mem_behead (s := i :: r) hi'))).
  by congr (norm_class _ _ _ _ _); apply: funext=> x; rewrite big_cons.
move=> x _.
have hq i : exists q : 'I_m -> 'I_m -> Y, i \in r ->
    (forall i0 i', has_norm_iterated_directional NY setT (g i)
      [:: coordinate_basis R i0; coordinate_basis R i'] x (q i0 i')) /\
    h i x = core q.
  case: (boolP (i \in r))=> hi; last by exists (fun _ _ => 0).
  by have [q hq] := (hg i hi).2 x Logic.I; exists q.
have [p hp] := choice hq.
exists (fun i0 i' => a *: \sum_(i <- r) p i i0 i'); split=> [i0 i'|].
  apply: (iterated_directional_linear_image hNY hNY (scale_linear a)
    (normr_ge0 a) (scale_bound a)).
  by apply: (iterated_directional_sum hNY)=> i hi; exact: (hp i hi).1.
rewrite elliptic_symbol_core_scale elliptic_symbol_core_sum.
by congr (_ *: _); apply: eq_big_seq=> i hi; exact: (hp i hi).2.
Qed.

(** Source for [federer_5_2_11_convolution_solution]: Federer 5.2.11,
    p. 549: if chi : R^m -> R^k satisfies a Hölder condition with
    exponent 0 < delta <= 1 and has compact support, then chi * E exists,
    is of class 2, and L(chi * E) = chi; here
      (chi * E)(x) = int E(w)(chi(x - w)) dL^m w. *)
Theorem federer_5_2_11_convolution_solution (chi : X -> Y)
    (r beta delta : R) :
  0 < delta <= 1 -> 0 <= beta ->
  (forall x y, NY (chi x - chi y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> chi x = 0) ->
  (exists g : X -> Y, is_bilinear_kernel_convolution hNY ev chi E g) /\
  forall g : X -> Y, is_bilinear_kernel_convolution hNY ev chi E g ->
    L g chi.
Proof.
move=> hD hBeta hHol hOff.
pose fl (l : 'I_k) (x : X) : R^o := dotY (chi x) (vb l).
have hHl l x y : `|fl l x - fl l y| <= beta * real_power (N (x - y)) delta.
  rewrite /fl -dot_sub; apply: le_trans (hHol x y).
  have h := inner_cauchy hY (chi x - chi y) (vb l).
  by rewrite euclidean_coordinate_unit_norm mulr1 in h.
have hOl l x : `|r| < N x -> fl l x = 0.
  move=> hx; rewrite /fl hOff; last exact: le_lt_trans (ler_norm r) hx.
  exact: (bil0l (inner_bilinear hY)).
have hl l : exists G : X -> Y,
    is_bilinear_kernel_convolution hNY B0 (fl l)
      (fun z => \sum_(w <- W) P (vb l) w z) G /\
    L G (fun x => (cJ * fl l x) *: vb l).
  have [M [b' [d' [hM hBd hMs hd' [hb' hH']]]]] :=
    holder_reduction hR hD hBeta (hHl l) (hOl l).
  have [G hG] := elliptic_convolution_exists hm hc l hM hBd (hOl l) hMs.
  exists (elliptic_convolution_laplacian A l (fl l) G); split.
    exact: (elliptic_convolution_laplacian_conv hm hc (normr_ge0 r) hM hBd
      (hOl l) hMs hd' hb' hH' hG).
  exact: (elliptic_convolution_operator_value hm hc (normr_ge0 r) hM hBd
    (hOl l) hMs hd' hb' hH' hG).
have [Gam hGam] := choice hl.
pose g0 (x : X) : Y := cJ^-1 *: \sum_(l < k) Gam l x.
have hg0 : is_bilinear_kernel_convolution hNY ev chi E g0.
  move=> x.
  have hs := total_vector_integral_sequence_sum
    (euclidean_lebesgue_is_measure R m) (index_enum 'I_k)
    (fun l => (hGam l).1 x).
  have h := vector_integral_linear_map hSepY
    (euclidean_lebesgue_is_measure R m) (scale_linear cJ^-1) (normr_ge0 _)
    (scale_bound _) hs.
  by move: h; congr (is_measure_vector_integral _ (partial_function_total _) _).
have hval : L g0 chi.
  have h := elliptic_operator_value_combination cJ^-1 (r := index_enum 'I_k)
    (fun l _ => (hGam l).2).
  move: h; congr (is_elliptic_operator_value _ _ _ _).
  apply: funext=> x; rewrite scaler_sumr -[RHS]euclidean_coordinate_expansion.
  apply: eq_bigr=> l _; rewrite scalerA mulrA mulVf ?mul1r.
    by rewrite /fl euclidean_inner_basis.
  exact: john_constant_neq0.
split; first by exists g0.
move=> g hg; have -> : g = g0.
  by apply: funext=> x; exact: (measure_vector_integral_unique (hg x) (hg0 x)).
exact: hval.
Qed.
End ConvolutionSolution.
