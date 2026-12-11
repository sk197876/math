(** Federer (1969), 5.2.11, p. 548: the scaling law of the derivative of
    the elementary solution E,
      D E(t x) = t^(1-m) D E(x)       for 0 <> x in R^m and 0 < t,
    for every m, including m = 1 and m = 2. For m odd, H_v is
    homogeneous of degree 3 (not only essentially homogeneous), so all
    its partial derivatives are positively homogeneous; this gives
      D_(i_1) ... D_(i_r) E(t x) = t^(2-m-r) D_(i_1) ... D_(i_r) E(x)
    for every r when m is odd, including r + m <= 2 (m = 1, r <= 1).
    For m even the case r = 1 is covered by
    federer_5_2_11_solution_partials_homogeneous, since then
    r + m >= 3. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology normedtype lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP EuclideanInnerProduct CoordinateProjection InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates LinearBasis RealNormUP
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormPartialDerivative NormIteratedDirectionalUP SphereIntegralOpenClass
  RealPower RealPowerNaturalHausdorff EssentialHomogeneityUP
  KernelDerivativeMeanZeroHomogeneity SymmetricForms EllipticSystemForms
  EllipticSymbolOperator EllipticSymbolProfile EllipticSymbolInverse
  EllipticKernelProfile EllipticKernelH LaplacianOperator CoordinatePartials
  EssentialCoordinatePartials EllipticElementarySolution EllipticSolutionLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SolutionScaling.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation vb := (@coordinate_basis R k).
Local Notation j := (elliptic_solution_order m).
Local Notation W := (laplacian_words m j).
Variable A : S_m H R^o 2.
Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.
Local Notation P v w :=
  (coordinate_partials NY (elliptic_kernel A (odd m) v) w).
Local Notation E := (elliptic_solution A).

(** Source for [elliptic_kernel_partials_odd_homogeneous]: Federer
    5.2.11, p. 548, with 5.2.8, p. 542: for m odd, H_v(t x) = t^3 H_v(x),
    hence D_(i_1) ... D_(i_r) H_v is positively homogeneous of degree
    3 - r on R^m ~ {0}. *)
Lemma elliptic_kernel_partials_odd_homogeneous (v : Y) (s : seq 'I_m) :
  odd m -> kernel_positively_homogeneous (3 - (size s)%:R) (P v s).
Proof.
move=> hodd; have hK := federer_5_2_11_kernel_class hc (odd m) v.
elim: s=> [|i s IH] /=.
  move=> x t hx ht; rewrite subr0 hodd.
  rewrite (federer_5_2_11_kernel_odd_homogeneous hc v hx ht).
  by rewrite (real_power_natural_exponent 3 (ltW ht)).
rewrite -[(size s).+1%:R]natr1 opprD addrA.
apply: (kernel_partial_derivative_homogeneous hNY (i := i) IH)=> w hw.
exact: (open_class_partial_smooth i (coordinate_partials_smooth s hK)).2.
Qed.

(** Source for [federer_5_2_11_solution_partials_homogeneous_odd]:
    Federer 5.2.11, p. 548: for m odd, x <> 0 and 0 < t,
      D_(i_1) ... D_(i_r) E(t x)(y) = t^(2-m-r) D_(i_1) ... D_(i_r) E(x)(y)
    for every r. *)
Theorem federer_5_2_11_solution_partials_homogeneous_odd (y : Y)
    (s : seq 'I_m) (x : X) (t : R) :
  odd m -> x != 0 -> 0 < t ->
  coordinate_partials NY (fun z => E z y) s (t *: x) =
    real_power t (2 - m%:R - (size s)%:R) *:
      coordinate_partials NY (fun z => E z y) s x.
Proof.
move=> hodd hx ht.
have htx := kernel_positive_dilation_nonzero hN hx ht.
rewrite (elliptic_solution_partials hc y s hx)
  (elliptic_solution_partials hc y s htx).
rewrite scalerA mulrC -scalerA; congr (_ *: _).
rewrite scaler_sumr; apply: eq_bigr=> l _.
rewrite scalerA mulrC -scalerA; congr (_ *: _).
rewrite scaler_sumr big_seq_cond [RHS]big_seq_cond.
apply: eq_bigr=> w /andP [hw _].
have hH := elliptic_kernel_partials_odd_homogeneous (vb l) (s ++ w) hodd.
rewrite (hH x t hx ht); congr (real_power t _ *: _).
rewrite size_cat (laplacian_words_size hw) elliptic_solution_order_double.
by rewrite hodd natrD -natr1; lra.
Qed.

(** Source for [federer_5_2_11_solution_derivative_homogeneous]:
    Federer 5.2.11, p. 548: for every m >= 1, x <> 0 and 0 < t,
      D E(t x) = t^(1-m) D E(x),
    stated for the partial derivatives D_i [E(.)(y)]. *)
Theorem federer_5_2_11_solution_derivative_homogeneous (y : Y) (i : 'I_m)
    (x : X) (t : R) :
  (0 < m)%N -> x != 0 -> 0 < t ->
  coordinate_partials NY (fun z => E z y) [:: i] (t *: x) =
    real_power t (1 - m%:R) *: coordinate_partials NY (fun z => E z y) [:: i] x.
Proof.
move=> hm hx ht.
have hE : 2 - m%:R - (size [:: i])%:R = 1 - m%:R :> R by rewrite /=; lra.
case hodd: (odd m).
  by rewrite (federer_5_2_11_solution_partials_homogeneous_odd y [:: i] hodd
    hx ht) hE.
have hm2 : (2 < m + size [:: i])%N.
  rewrite /= addn1 ltnS; case: m hm hodd {hE hx x i}=> [|[|n]] //.
rewrite (federer_5_2_11_solution_partials_homogeneous hc y hm2 hx ht).
by rewrite hE.
Qed.
End SolutionScaling.
